/*
 * hqc_prime.c  --  HQC-like PKE over a prime field F_p (test program)
 *
 *   ring   R = F_p[X]/(X^n - 1)           (n prime, p > n)
 *   code   RS[n,k] over F_p, evaluation points 0..n-1, Gao decoder
 *   keys   x,y sparse (weight w), h random, s = x + h*y
 *   enc    u = r1 + h*r2 ,  v = RS(m) + s*r2 + e
 *   dec    v - u*y = RS(m) + (x*r2 - r1*y + e)   -> Gao decode
 *   all nonzero values of x,y,r1,r2,e and all message symbols are uniform in F_p
 *
 * NOT constant time, NOT cryptographically secure RNG: for parameter
 * experiments only (no FO transform, no hashing).
 *
 * build:  cc -O2 -o hqc_prime hqc_prime.c -lm
 *
 * usage:  ./hqc_prime table [-n N] [-p P] [-b BITS] [-a WMIN] [-z WMAX] [-d WSTEP]
 *            DFR table: noise density rho, required t, k for Gao / GS(approx)
 *            DFR target = 2^-BITS (default 128).  wr = we = w.
 *         ./hqc_prime noise [-n N] [-p P] [-k K] [-w W] [-r WR] [-e WE] [-T TRIALS] [-s SEED]
 *            decode only the noise (zero codeword), count Gao failures
 *         ./hqc_prime pke   [same options]
 *            full keygen / encrypt / decrypt round trips with random messages
 *
 *   defaults: n=20011 p=20023 k=5000 w=56 wr=w we=w T=3 seed=1
 *   (n=20011 is prime and p=20023 is a primitive root mod n, so
 *    X^n-1 = (X-1)*(irreducible) in F_p[X]; ring check is printed.)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

typedef uint32_t u32;
typedef uint64_t u64;

static u32 P = 20023, N = 20011;

/* ---------- RNG (xorshift64*) ---------- */
static u64 rs_ = 88172645463325252ULL;
static u64 rnd(void) {
    rs_ ^= rs_ >> 12; rs_ ^= rs_ << 25; rs_ ^= rs_ >> 27;
    return rs_ * 2685821657736338717ULL;
}
static u32 rnd_mod(u32 m) { return (u32)(rnd() % m); }
static u32 rnd_nz(void) { return 1 + rnd_mod(P - 1); }

/* ---------- field ---------- */
static inline u32 mulm(u32 a, u32 b) { return (u32)((u64)a * b % P); }
static inline u32 addm(u32 a, u32 b) { u32 c = a + b; return c >= P ? c - P : c; }
static inline u32 subm(u32 a, u32 b) { return a >= b ? a - b : a + P - b; }
static u32 powm(u32 a, u64 e) {
    u32 r = 1;
    while (e) { if (e & 1) r = mulm(r, a); a = mulm(a, a); e >>= 1; }
    return r;
}
static u32 invm(u32 a) { return powm(a, P - 2); }

/* ---------- ring check: is p a primitive root mod n ? ---------- */
static u64 powmod64(u64 a, u64 e, u64 m) {
    u64 r = 1; a %= m;
    while (e) { if (e & 1) r = r * a % m; a = a * a % m; e >>= 1; }
    return r;
}
static int is_prime(u32 x) {
    if (x < 2) return 0;
    for (u32 d = 2; (u64)d * d <= x; d++) if (x % d == 0) return 0;
    return 1;
}
static int p_prim_root_mod_n(void) {
    u32 m = N - 1, f = m;
    if (powmod64(P, m, N) != 1) return 0;
    for (u32 q = 2; (u64)q * q <= f; q++) {
        if (f % q == 0) {
            if (powmod64(P, m / q, N) == 1) return 0;
            while (f % q == 0) f /= q;
        }
    }
    if (f > 1 && powmod64(P, m / f, N) == 1) return 0;
    return 1;
}

/* ---------- sparse vectors ---------- */
typedef struct { int w; int *pos; u32 *val; } sparse_t;

static sparse_t sp_new(int w) {
    sparse_t s; s.w = w;
    s.pos = malloc(sizeof(int) * (w ? w : 1));
    s.val = malloc(sizeof(u32) * (w ? w : 1));
    char *used = calloc(N, 1);
    for (int i = 0; i < w; i++) {
        int p;
        do p = rnd_mod(N); while (used[p]);
        used[p] = 1; s.pos[i] = p; s.val[i] = rnd_nz();
    }
    free(used);
    return s;
}
static void sp_free(sparse_t *s) { free(s->pos); free(s->val); }

/* out[] += sign * a * d   (a sparse, d dense), cyclic mod X^n-1 */
static void sp_mul_dense_acc(u64 *acc, const sparse_t *a, const u32 *d) {
    for (int t = 0; t < a->w; t++) {
        int sh = a->pos[t]; u64 c = a->val[t];
        for (u32 i = 0; i < N - sh; i++) acc[i + sh] += c * d[i];
        for (u32 i = N - sh; i < N; i++) acc[i + sh - N] += c * d[i];
    }
}
static void sp_to_dense(const sparse_t *a, u32 *d) {
    memset(d, 0, sizeof(u32) * N);
    for (int t = 0; t < a->w; t++) d[a->pos[t]] = addm(d[a->pos[t]], a->val[t]);
}

/* ---------- polynomial helpers ---------- */
static int pdeg(const u32 *a, int top) { while (top >= 0 && a[top] == 0) top--; return top; }

/* ---------- Gao decoder for RS[n,k], points 0..n-1 ---------- */
static u32 *G0 = NULL;   /* prod (x - i), degree n */
static u32 *INVD = NULL; /* 1 / g0'(i) */

static void gao_init(void) {
    if (G0) return;
    G0 = calloc(N + 2, sizeof(u32));
    G0[0] = 1;
    int deg = 0;
    for (u32 i = 0; i < N; i++) {           /* multiply by (x - i) */
        u32 ni = subm(0, i);
        for (int j = deg + 1; j >= 1; j--) G0[j] = addm(G0[j - 1], mulm(G0[j], ni));
        G0[0] = mulm(G0[0], ni);
        deg++;
    }
    /* g0'(i) = i! * (n-1-i)! * (-1)^(n-1-i) */
    u32 *fact = malloc(sizeof(u32) * N), *ifact = malloc(sizeof(u32) * N);
    fact[0] = 1;
    for (u32 i = 1; i < N; i++) fact[i] = mulm(fact[i - 1], i);
    ifact[N - 1] = invm(fact[N - 1]);
    for (u32 i = N - 1; i >= 1; i--) ifact[i - 1] = mulm(ifact[i], i);
    INVD = malloc(sizeof(u32) * N);
    for (u32 i = 0; i < N; i++) {
        u32 v = mulm(ifact[i], ifact[N - 1 - i]);       /* 1/(i!(n-1-i)!) */
        if ((N - 1 - i) & 1) v = subm(0, v);
        INVD[i] = v;
    }
    free(fact); free(ifact);
}

/* returns 1 on success and writes msg[0..k-1] */
static int gao_decode(const u32 *recv, int k, u32 *msg) {
    int n = (int)N;
    gao_init();
    /* g1 = interpolation of recv (deg < n):  sum_i recv_i/g0'(i) * g0/(x-i) */
    u64 *acc = calloc(n + 1, sizeof(u64));
    u32 *q = malloc(sizeof(u32) * (n + 1));
    for (int i = 0; i < n; i++) {
        if (recv[i] == 0) continue;
        u32 w = mulm(recv[i], INVD[i]);
        /* synthetic division of g0 by (x - i): q has degree n-1 */
        u32 carry = 0;
        for (int j = n; j >= 1; j--) {
            carry = addm(G0[j], mulm(carry, (u32)i));
            q[j - 1] = carry;
        }
        for (int j = 0; j < n; j++) acc[j] += (u64)w * q[j];
    }
    u32 *r0 = calloc(n + 2, sizeof(u32)), *r1 = calloc(n + 2, sizeof(u32));
    u32 *t0 = calloc(n + 2, sizeof(u32)), *t1 = calloc(n + 2, sizeof(u32));
    memcpy(r0, G0, sizeof(u32) * (n + 1));
    for (int j = 0; j < n; j++) r1[j] = (u32)(acc[j] % P);
    t1[0] = 1;
    free(acc); free(q);

    int d0 = n, d1 = pdeg(r1, n - 1), dt1 = 0;
    while (2 * d1 >= n + k) {
        u32 inv = invm(r1[d1]);
        while (d0 >= d1) {
            u32 c = mulm(r0[d0], inv);
            int s = d0 - d1;
            if (c) {
                for (int j = 0; j <= d1; j++) r0[s + j] = subm(r0[s + j], mulm(c, r1[j]));
                for (int j = 0; j <= dt1; j++) t0[s + j] = subm(t0[s + j], mulm(c, t1[j]));
            }
            d0 = pdeg(r0, d0 - 1);
        }
        u32 *tmp;
        tmp = r0; r0 = r1; r1 = tmp;
        tmp = t0; t0 = t1; t1 = tmp;
        d0 = d1;
        d1 = pdeg(r1, d0 - 1);
        dt1 = pdeg(t1, n);
    }
    /* now g = r1, v = t1.  f = g / v must be exact with deg f < k */
    int ok = 0;
    int dv = pdeg(t1, n), dg = pdeg(r1, n);
    if (dv >= 0) {
        u32 *g = malloc(sizeof(u32) * (n + 2));
        memcpy(g, r1, sizeof(u32) * (n + 2));
        u32 *f = calloc(n + 2, sizeof(u32));
        u32 inv = invm(t1[dv]);
        int dgc = dg;
        while (dgc >= dv) {
            u32 c = mulm(g[dgc], inv);
            int s = dgc - dv;
            f[s] = c;
            for (int j = 0; j <= dv; j++) g[s + j] = subm(g[s + j], mulm(c, t1[j]));
            dgc = pdeg(g, dgc - 1);
        }
        if (dgc < 0 && pdeg(f, n) < k) {
            ok = 1;
            for (int j = 0; j < k; j++) msg[j] = f[j];
        }
        free(g); free(f);
    }
    free(r0); free(r1); free(t0); free(t1);
    return ok;
}

/* encode: c_i = sum_j m_j i^j */
static void rs_encode(const u32 *m, int k, u32 *c) {
    for (u32 i = 0; i < N; i++) {
        u32 a = 0;
        for (int j = k - 1; j >= 0; j--) a = addm(mulm(a, i), m[j]);
        c[i] = a;
    }
}

/* ---------- DFR table ---------- */
static double log_tail(int n, double rho, int t) { /* ln P(Bin(n,rho) > t) */
    double lp = log(rho), lq = log1p(-rho), mx = -1e300;
    int hi = n < t + 6000 ? n : t + 6000;
    double *v = malloc(sizeof(double) * (hi - t + 1));
    int c = 0;
    for (int k = t + 1; k <= hi; k++) {
        double x = lgamma(n + 1.0) - lgamma(k + 1.0) - lgamma(n - k + 1.0) + k * lp + (n - k) * lq;
        v[c++] = x; if (x > mx) mx = x;
    }
    double s = 0;
    for (int i = 0; i < c; i++) s += exp(v[i] - mx);
    free(v);
    return c ? mx + log(s) : -1e300;
}
static int need_t(int n, double rho, double bits) {
    double target = -bits * log(2.0);
    int lo = 0, hi = n;
    while (lo < hi) {
        int mid = (lo + hi) / 2;
        if (log_tail(n, rho, mid) <= target) hi = mid; else lo = mid + 1;
    }
    return lo;
}
static double noise_density(int n, int w, int wr, int we) {
    double a = (double)w * wr / n, c = (double)we / n;
    return 1.0 - (1.0 - a) * (1.0 - a) * (1.0 - c);
}

/* ---------- noise sampling:  x*r2 - r1*y + e  (dense) ---------- */
static void sample_noise(u32 *out, int w, int wr, int we, sparse_t *x_, sparse_t *y_, sparse_t *r1_, sparse_t *r2_, sparse_t *e_) {
    u64 *acc = calloc(N, sizeof(u64));
    for (int i = 0; i < x_->w; i++)
        for (int j = 0; j < r2_->w; j++) {
            u32 p = (x_->pos[i] + r2_->pos[j]) % N;
            acc[p] += (u64)x_->val[i] * r2_->val[j];
        }
    for (int i = 0; i < r1_->w; i++)
        for (int j = 0; j < y_->w; j++) {
            u32 p = (r1_->pos[i] + y_->pos[j]) % N;
            acc[p] += (u64)(P - r1_->val[i]) * y_->val[j];
        }
    for (int i = 0; i < e_->w; i++) acc[e_->pos[i]] += e_->val[i];
    for (u32 i = 0; i < N; i++) out[i] = (u32)(acc[i] % P);
    free(acc);
    (void)w; (void)wr; (void)we;
}

static int weight(const u32 *a) { int c = 0; for (u32 i = 0; i < N; i++) c += a[i] != 0; return c; }

/* ---------- main ---------- */
int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s table|noise|pke [options]  (see header)\n", argv[0]); return 1; }
    const char *mode = argv[1];
    int k = 5000, w = 56, wr = -1, we = -1, T = 3, bits = 128, wmin = 20, wmax = 80, wstep = 2;
    u64 seed = 1;
    for (int i = 2; i + 1 < argc; i += 2) {
        const char *o = argv[i]; long v = atol(argv[i + 1]);
        if (!strcmp(o, "-n")) N = (u32)v; else if (!strcmp(o, "-p")) P = (u32)v;
        else if (!strcmp(o, "-k")) k = (int)v; else if (!strcmp(o, "-w")) w = (int)v;
        else if (!strcmp(o, "-r")) wr = (int)v; else if (!strcmp(o, "-e")) we = (int)v;
        else if (!strcmp(o, "-T")) T = (int)v; else if (!strcmp(o, "-s")) seed = (u64)v;
        else if (!strcmp(o, "-b")) bits = (int)v;
        else if (!strcmp(o, "-a")) wmin = (int)v; else if (!strcmp(o, "-z")) wmax = (int)v;
        else if (!strcmp(o, "-d")) wstep = (int)v;
        else { fprintf(stderr, "unknown option %s\n", o); return 1; }
    }
    if (wr < 0) wr = w;
    if (we < 0) we = w;
    rs_ = 88172645463325252ULL ^ (seed * 0x9E3779B97F4A7C15ULL);
    for (int i = 0; i < 8; i++) rnd();

    if (!is_prime(N) || !is_prime(P) || P <= N) { fprintf(stderr, "need primes with p > n (n=%u p=%u)\n", N, P); return 1; }
    printf("n=%u p=%u (%.2f bits/symbol)  p primitive root mod n: %s\n", N, P, log2((double)P),
           p_prim_root_mod_n() ? "yes (X^n-1 = (X-1)*irreducible)" : "NO (X^n-1 splits further: weaker ring)");

    if (!strcmp(mode, "table")) {
        printf("target DFR 2^-%d, wr=we=w, rho = 1-(1-w*wr/n)^2(1-we/n)\n", bits);
        printf("   w    rho      t   k_Gao  rate   k_GS(approx) rate   msg_bits(Gao)\n");
        for (int ww = wmin; ww <= wmax; ww += wstep) {
            double rho = noise_density(N, ww, ww, ww);
            int t = need_t(N, rho, bits);
            long kg = (long)N - 2L * t;
            long kgs = (long)(((double)(N - t) * (N - t)) / N);
            if (t >= (int)N) { kg = kgs = 0; }
            if (kg > 0)
                printf("%4d  %.4f %6d %7ld %5.3f %9ld   %5.3f   %.0f\n", ww, rho, t, kg, (double)kg / N, kgs, (double)kgs / N, kg * log2((double)P));
            else
                printf("%4d  %.4f %6d     n/a    -  %9ld   %5.3f   -\n", ww, rho, t, kgs, (double)kgs / N);
        }
        return 0;
    }

    if (k >= (int)N) { fprintf(stderr, "k must be < n\n"); return 1; }
    int tmax = ((int)N - k) / 2;
    printf("RS[%u,%d]  Gao corrects up to %d errors;  w=%d wr=%d we=%d  expected noise weight ~ %.0f\n",
           N, k, tmax, w, wr, we, noise_density(N, w, wr, we) * N);

    u32 *noise = malloc(sizeof(u32) * N), *recv = malloc(sizeof(u32) * N);
    u32 *msg = malloc(sizeof(u32) * k), *dec = malloc(sizeof(u32) * k);
    int fails = 0, over = 0;

    if (!strcmp(mode, "noise")) {
        for (int tr = 0; tr < T; tr++) {
            sparse_t x = sp_new(w), y = sp_new(w), r1 = sp_new(wr), r2 = sp_new(wr), e = sp_new(we);
            sample_noise(noise, w, wr, we, &x, &y, &r1, &r2, &e);
            int wt = weight(noise);
            clock_t c0 = clock();
            int ok = gao_decode(noise, k, dec);
            if (ok) for (int j = 0; j < k; j++) if (dec[j]) ok = 0;   /* must be the zero word */
            if (!ok) fails++;
            if (wt > tmax) over++;
            printf("trial %d: noise weight %d (%s limit %d)  decode %s  %.2fs\n", tr, wt, wt > tmax ? ">" : "<=", tmax, ok ? "OK" : "FAIL", (double)(clock() - c0) / CLOCKS_PER_SEC);
            sp_free(&x); sp_free(&y); sp_free(&r1); sp_free(&r2); sp_free(&e);
        }
        printf("failures %d / %d   (weight over limit: %d)\n", fails, T, over);
        return 0;
    }

    if (!strcmp(mode, "pke")) {
        u32 *h = malloc(sizeof(u32) * N), *s = malloc(sizeof(u32) * N);
        u32 *cw = malloc(sizeof(u32) * N), *u = malloc(sizeof(u32) * N), *v = malloc(sizeof(u32) * N);
        for (int tr = 0; tr < T; tr++) {
            clock_t c0 = clock();
            /* keygen */
            for (u32 i = 0; i < N; i++) h[i] = rnd_mod(P);
            sparse_t x = sp_new(w), y = sp_new(w);
            u64 *acc = calloc(N, sizeof(u64));
            sp_mul_dense_acc(acc, &y, h);
            for (int i = 0; i < x.w; i++) acc[x.pos[i]] += x.val[i];
            for (u32 i = 0; i < N; i++) s[i] = (u32)(acc[i] % P);
            /* encrypt */
            for (int j = 0; j < k; j++) msg[j] = rnd_mod(P);
            rs_encode(msg, k, cw);
            sparse_t r1 = sp_new(wr), r2 = sp_new(wr), e = sp_new(we);
            memset(acc, 0, sizeof(u64) * N);
            sp_mul_dense_acc(acc, &r2, h);
            for (int i = 0; i < r1.w; i++) acc[r1.pos[i]] += r1.val[i];
            for (u32 i = 0; i < N; i++) u[i] = (u32)(acc[i] % P);
            memset(acc, 0, sizeof(u64) * N);
            sp_mul_dense_acc(acc, &r2, s);
            for (int i = 0; i < e.w; i++) acc[e.pos[i]] += e.val[i];
            for (u32 i = 0; i < N; i++) v[i] = (u32)((acc[i] + cw[i]) % P);
            /* decrypt: v - u*y */
            memset(acc, 0, sizeof(u64) * N);
            sp_mul_dense_acc(acc, &y, u);
            for (u32 i = 0; i < N; i++) recv[i] = subm(v[i], (u32)(acc[i] % P));
            int wt = 0;
            for (u32 i = 0; i < N; i++) wt += recv[i] != cw[i];
            int ok = gao_decode(recv, k, dec);
            if (ok) for (int j = 0; j < k; j++) if (dec[j] != msg[j]) ok = 0;
            if (!ok) fails++;
            if (wt > tmax) over++;
            printf("trial %d: noise weight %d (%s limit %d)  decrypt %s  %.2fs\n", tr, wt, wt > tmax ? ">" : "<=", tmax, ok ? "OK" : "FAIL", (double)(clock() - c0) / CLOCKS_PER_SEC);
            free(acc);
            sp_free(&x); sp_free(&y); sp_free(&r1); sp_free(&r2); sp_free(&e);
        }
        printf("failures %d / %d   (weight over limit: %d)\n", fails, T, over);
        return 0;
    }

    fprintf(stderr, "unknown mode %s\n", mode);
    return 1;
}
