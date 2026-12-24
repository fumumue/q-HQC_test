/*
 * cab_ag_error_recovery.c   (k = 2 .. N/2 version)
 *
 * One-point AG code on the curve C: y^64 + y = x^5 over GF(2^12)
 *   (genus g = 126, 20224 affine rational points + Q_inf, a maximal curve).
 *   pole orders at Q_inf: x -> 64, y -> 5, basis y^i x^j (0<=j<=4), weight 5i+64j.
 *   Code: C = { (f(P_1),...,f(P_N)) : f in L(m Q_inf) },  k = dim L(m Q_inf).
 *   m is chosen as the k-th smallest weight, so that dim = k exactly (k=2 -> m=5, <1,y>).
 *   k can be anything from 1 up to N/2.
 *
 * Decoder (deterministic unique decoder, "basic algorithm" / Berlekamp-Welch type):
 *   Find Lambda, N in R = F[x,y]/(C) with Lambda(P) r_P = N(P) at every point,
 *   pole(Lambda) <= W, pole(N) <= W+m, Lambda != 0.
 *   R is a free F[y]-module with basis 1,x,..,x^4, so (Lambda,N) is a vector of 10
 *   polynomials in y.  The solution module is built by a weighted Kotter-type
 *   interpolation (one linear condition per received symbol); the minimal
 *   weighted-degree basis vector is the answer.  Then f = N / Lambda (exact division
 *   in R), c = f(P), and the whole error vector is E = r - c.
 *   Guaranteed to work whenever there is W with  dim L(W Q_inf) > e  and  W + m < N - e
 *   (printed as "guaranteed t").  Works for any N <= number of points.
 *
 * Build:
 *   cc -O2 -march=native -std=c11 -fopenmp cab_ag_error_recovery.c -o cab_ag_error_recovery
 *   (-fopenmp is optional; without it the program runs single threaded)
 *
 * Run:
 *   ./cab_ag_error_recovery [seed] [N] [k] [error_weight]
 * Example (N=20000, k=2000, 6000 errors):
 *   ./cab_ag_error_recovery 1 20000 2000 6000
 *
 * Output:
 *   recovered_error.txt : "index recovered_E original_E" for all N coordinates
 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif

#define Q 4096
#define MASK 0x0fff
#define RED 0x1053
#define MAX_POINTS 20300
#define WTX 64            /* pole order of x */
#define WTY 5             /* pole order of y */
#define GENUS 126
#define NC 10             /* 5 components of Lambda + 5 components of N */
#define WLIM 200000

typedef uint16_t gf;

/* ------------------------------------------------------------ GF(4096) */
static gf gexp[2 * 4095 + 2];
static int glog[Q];
static gf (*MUL)[Q];      /* full multiplication table, 32 MB */

static void gf_init(void) {
    unsigned x = 1;
    for (int i = 0; i < 4095; ++i) {
        gexp[i] = (gf)x; glog[x] = i;
        x <<= 1;
        if (x & 0x1000u) x ^= RED;
    }
    if (x != 1) { fprintf(stderr, "polynomial not primitive\n"); exit(2); }
    for (int i = 4095; i < 2 * 4095 + 2; ++i) gexp[i] = gexp[i - 4095];
    glog[0] = -1;
    MUL = malloc((size_t)Q * Q * sizeof(gf));
    if (!MUL) { fprintf(stderr, "alloc failed\n"); exit(2); }
    for (int a = 0; a < Q; ++a) {
        MUL[a][0] = 0;
        for (int b = 1; b < Q; ++b)
            MUL[a][b] = a ? gexp[glog[a] + glog[b]] : 0;
    }
}
static inline gf gmul(gf a, gf b) { return MUL[a][b]; }
static inline gf ginv(gf a) { return gexp[4095 - glog[a]]; }

/* --------------------------------------------------------------- RNG */
static uint32_t rng_state = 1;
static uint32_t rnd32(void) {
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 17;
    rng_state ^= rng_state << 5;
    return rng_state;
}
static gf rndgf_nonzero(void) { return (gf)(1 + rnd32() % (Q - 1)); }

static double now(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}

/* ------------------------------------------------------ curve points */
static gf px[MAX_POINTS], py[MAX_POINTS];
static int npoints;

static void enumerate_points(void) {
    gf lmap[Q];
    for (int y = 0; y < Q; ++y) {
        gf t = (gf)y;
        for (int s = 0; s < 6; ++s) t = gmul(t, t);      /* y^64 */
        lmap[y] = t ^ (gf)y;
    }
    npoints = 0;
    for (int x = 0; x < Q; ++x) {
        gf x2 = gmul((gf)x, (gf)x), x4 = gmul(x2, x2);
        gf rhs = gmul(x4, (gf)x);                         /* x^5 */
        for (int y = 0; y < Q; ++y)
            if (lmap[y] == rhs) {
                if (npoints >= MAX_POINTS) { fprintf(stderr, "overflow\n"); exit(2); }
                px[npoints] = (gf)x; py[npoints] = (gf)y; ++npoints;
            }
    }
}

/* ----------------------------------------------- weights / semigroup */
static inline int w_j(int w) { return (4 * w) % 5; }              /* x exponent */
static inline int is_member(int w) { return w >= 0 && w >= WTX * w_j(w); }
static inline int w_i(int w) { return (w - WTX * w_j(w)) / WTY; } /* y exponent */

/* ------------------------------------------------------ evaluation  */
/* fcoef[w] = coefficient of the basis monomial of weight w (w<=m). */
static void eval_code(gf *out, const gf *fcoef, int m, const gf *X, const gf *Y, int n) {
    int L = m / WTY + 1;
    gf *fy = calloc((size_t)5 * L, sizeof(gf));
    for (int w = 0; w <= m; ++w)
        if (is_member(w) && fcoef[w]) fy[(size_t)w_j(w) * L + w_i(w)] = fcoef[w];
    for (int p = 0; p < n; ++p) {
        const gf *row = MUL[Y[p]];
        gf a0 = 0, a1 = 0, a2 = 0, a3 = 0, a4 = 0;
        for (int t = L - 1; t >= 0; --t) {
            a0 = row[a0] ^ fy[t];
            a1 = row[a1] ^ fy[L + t];
            a2 = row[a2] ^ fy[2 * L + t];
            a3 = row[a3] ^ fy[3 * L + t];
            a4 = row[a4] ^ fy[4 * L + t];
        }
        const gf *rx = MUL[X[p]];
        gf v = a4;
        v = rx[v] ^ a3; v = rx[v] ^ a2; v = rx[v] ^ a1; v = rx[v] ^ a0;
        out[p] = v;
    }
    free(fy);
}

/* ------------------------------------------------------------ decoder */
typedef struct { gf *c[NC]; int len[NC]; int wdeg; } Vec;
static int CAP;

static inline long vkey(const Vec *v, int pos) { return (long)v->wdeg * 16 + pos; }

/*
 * Interpolation: returns 1 and fills Lam[w], Nn[w] (coefficients indexed by weight)
 * with the minimal weighted-degree solution.
 */
static int interpolate(const gf *r, const gf *X, const gf *Y, int n, int m,
                       gf *Lam, gf *Nn, int wmax, int *wdeg_out) {
    CAP = n + m + 700;
    Vec B[NC];
    for (int i = 0; i < NC; ++i) {
        for (int c = 0; c < NC; ++c) { B[i].c[c] = calloc((size_t)CAP, sizeof(gf)); B[i].len[c] = 0; }
        B[i].c[i][0] = 1; B[i].len[i] = 1;
        B[i].wdeg = WTX * (i % 5) - (i >= 5 ? m : 0);
    }
    /* order points by y so that points with the same y are consecutive */
    int *cnt = calloc(Q + 1, sizeof(int)), *ord = malloc((size_t)n * sizeof(int));
    for (int p = 0; p < n; ++p) cnt[Y[p] + 1]++;
    for (int v = 0; v < Q; ++v) cnt[v + 1] += cnt[v];
    for (int p = 0; p < n; ++p) ord[cnt[Y[p]]++] = p;

    static gf val[NC][NC];
    int idx = 0;
    while (idx < n) {
        gf yb = Y[ord[idx]];
        int end = idx;
        while (end < n && Y[ord[end]] == yb) ++end;

        /* values of all basis polynomials at y = yb (Horner, 10 chains in parallel) */
        const gf *rowy = MUL[yb];
        #pragma omp parallel for schedule(static)
        for (int i = 0; i < NC; ++i) {
            int Lm = 0;
            for (int c = 0; c < NC; ++c) if (B[i].len[c] > Lm) Lm = B[i].len[c];
            gf acc[NC] = {0};
            for (int t = Lm - 1; t >= 0; --t)
                for (int c = 0; c < NC; ++c) acc[c] = rowy[acc[c]] ^ B[i].c[c][t];
            for (int c = 0; c < NC; ++c) val[i][c] = acc[c];
        }

        for (int q = idx; q < end; ++q) {
            int p = ord[q];
            gf phi[NC], xp = X[p], pw = 1;
            for (int j = 0; j < 5; ++j) {
                phi[j] = gmul(pw, r[p]);   /* Lambda_j * x^j * r */
                phi[5 + j] = pw;           /* N_j * x^j          */
                pw = gmul(pw, xp);
            }
            gf d[NC];
            int ip = -1;
            for (int i = 0; i < NC; ++i) {
                gf s = 0;
                for (int c = 0; c < NC; ++c) s ^= MUL[phi[c]][val[i][c]];
                d[i] = s;
                if (s && (ip < 0 || vkey(&B[i], i) < vkey(&B[ip], ip))) ip = i;
            }
            if (ip < 0) continue;
            gf dinv = ginv(d[ip]);

            #pragma omp parallel for schedule(dynamic, 1)
            for (int i = 0; i < NC; ++i) {
                if (i == ip || !d[i]) continue;
                gf ratio = gmul(d[i], dinv);
                const gf *rr = MUL[ratio];
                for (int c = 0; c < NC; ++c) {
                    int Ls = B[ip].len[c];
                    if (!Ls) continue;
                    gf *dst = B[i].c[c]; const gf *src = B[ip].c[c];
                    for (int t = 0; t < Ls; ++t) dst[t] ^= rr[src[t]];
                    if (B[i].len[c] < Ls) B[i].len[c] = Ls;
                    val[i][c] ^= rr[val[ip][c]];
                }
            }
            /* pivot *= (y - yb) */
            for (int c = 0; c < NC; ++c) {
                int L = B[ip].len[c];
                if (!L) continue;
                if (L + 1 > CAP) { fprintf(stderr, "degree overflow\n"); exit(3); }
                gf *a = B[ip].c[c];
                a[L] = a[L - 1];
                for (int t = L - 1; t >= 1; --t) a[t] = a[t - 1] ^ rowy[a[t]];
                a[0] = rowy[a[0]];
                B[ip].len[c] = L + 1;
                val[ip][c] = 0;
            }
            B[ip].wdeg += WTY;
        }
        idx = end;
    }
    free(cnt); free(ord);

    int im = 0;
    for (int i = 1; i < NC; ++i) if (vkey(&B[i], i) < vkey(&B[im], im)) im = i;
    *wdeg_out = B[im].wdeg;
    memset(Lam, 0, (size_t)(wmax + 1) * sizeof(gf));
    memset(Nn, 0, (size_t)(wmax + 1) * sizeof(gf));
    int ok = 1;
    for (int c = 0; c < NC; ++c) {
        int j = c % 5; gf *dstw = c < 5 ? Lam : Nn;
        for (int t = 0; t < B[im].len[c]; ++t) {
            if (!B[im].c[c][t]) continue;
            int w = WTY * t + WTX * j;
            if (w > wmax) { ok = 0; continue; }
            dstw[w] = B[im].c[c][t];
        }
    }
    for (int i = 0; i < NC; ++i) for (int c = 0; c < NC; ++c) free(B[i].c[c]);
    return ok;
}

/* f = N / Lambda in R, by leading weight.  Returns 1 if division is exact. */
static int divide_R(const gf *Lam, const gf *Nn, int wmax, int m, gf *fq) {
    int wL = -1, wN = -1;
    for (int w = wmax; w >= 0; --w) { if (!wL + 1 && 0) {} }
    for (int w = wmax; w >= 0; --w) if (Lam[w]) { wL = w; break; }
    for (int w = wmax; w >= 0; --w) if (Nn[w]) { wN = w; break; }
    if (wL < 0) return 0;
    gf *rem = malloc((size_t)(wmax + 1) * sizeof(gf));
    memcpy(rem, Nn, (size_t)(wmax + 1) * sizeof(gf));
    int nl = 0; int *lw = malloc((size_t)(wL + 1) * sizeof(int));
    for (int w = 0; w <= wL; ++w) if (Lam[w]) lw[nl++] = w;
    gf linv = ginv(Lam[wL]);
    memset(fq, 0, (size_t)(m + 1) * sizeof(gf));
    int ok = 1;
    for (int w = wN; w >= wL && ok; --w) {
        if (!rem[w]) continue;
        int u = w - wL;
        if (!is_member(u) || u > m) { ok = 0; break; }
        gf qc = gmul(rem[w], linv);
        fq[u] = qc;
        int ju = w_j(u), iu = w_i(u);
        const gf *rq = MUL[qc];
        for (int a = 0; a < nl; ++a) {
            int v = lw[a];
            int J = ju + w_j(v), I = iu + w_i(v);
            gf term = rq[Lam[v]];
            if (J < 5) rem[WTY * I + WTX * J] ^= term;
            else {
                rem[WTY * (I + 64) + WTX * (J - 5)] ^= term;
                rem[WTY * (I + 1) + WTX * (J - 5)] ^= term;
            }
        }
    }
    if (ok) for (int w = 0; w <= wmax; ++w) if (rem[w]) { ok = 0; break; }
    free(rem); free(lw);
    return ok;
}

/* Print only nonzero components of an error vector. */
static void print_error_vector(const char *title,
                               const gf *v, int n) {
    int weight = 0;

    for (int i = 0; i < n; ++i)
        if (v[i]) ++weight;

    printf("\n========== %s ==========\n", title);
    printf("length = %d, weight = %d\n", n, weight);

    if (weight == 0) {
        printf("(all zero)\n");
        return;
    }

    for (int i = 0; i < n; ++i) {
        if (v[i])
            printf("E[%d] = 0x%03x\n", i, v[i]);
    }
}

static void shuffle_int(int *v, int n) {
    for (int i = n - 1; i > 0; --i) {
        int j = (int)(rnd32() % (uint32_t)(i + 1));
        int t = v[i]; v[i] = v[j]; v[j] = t;
    }
}

static void print_codeword(const char *title,
                           const gf *v, int n)
{
    printf("\n========== %s ==========\n", title);
    printf("length = %d\n", n);

    for (int i = 0; i < n; ++i) {
        printf("c[%d] = 0x%03x\n", i, v[i]);
    }
}

int main(int argc, char **argv) {
    unsigned seed = argc > 1 ? (unsigned)strtoul(argv[1], NULL, 0) : (unsigned)time(NULL);
    int n = argc > 2 ? atoi(argv[2]) : 20000;
    int k = argc > 3 ? atoi(argv[3]) : 2000;
    int w = argc > 4 ? atoi(argv[4]) : 6000;
    rng_state = seed ? seed : 1;

    if (n <= 1 || k < 1 || k > n / 2 || w < 0 || w > n) {
        fprintf(stderr, "usage: %s [seed] [N>=2] [k: 1..N/2] [error_weight 0..N]\n", argv[0]);
        return 2;
    }
    gf_init();
    double t0 = now();
    enumerate_points();
    if (n > npoints) { fprintf(stderr, "N=%d exceeds affine point count %d\n", n, npoints); return 2; }

    /* m = k-th smallest weight of <5,64>  ->  dim L(mQ) = k */
    int m = -1, cntk = 0;
    for (int ww = 0; ww < WLIM; ++ww) if (is_member(ww) && ++cntk == k) { m = ww; break; }
    if (m < 0 || m >= n) { fprintf(stderr, "m=%d must be < N\n", m); return 2; }

    /* guaranteed error-correction radius */
    static int ell[WLIM];
    { int c = 0; for (int ww = 0; ww < WLIM; ++ww) { c += is_member(ww); ell[ww] = c; } }
    int tguar = -1;
    for (int e = 0; e < n; ++e) {
        int Wn = 0;
        while (Wn < WLIM - 1 && ell[Wn] <= e) ++Wn;
        if (Wn + m < n - e) tguar = e; else break;
    }

    gf *Y = malloc((size_t)n * sizeof(gf)), *X = malloc((size_t)n * sizeof(gf));
    gf *c = calloc((size_t)n, sizeof(gf)), *r = calloc((size_t)n, sizeof(gf));
    gf *e = calloc((size_t)n, sizeof(gf)), *ehat = calloc((size_t)n, sizeof(gf));
    int *perm = malloc((size_t)n * sizeof(int));
    gf *fcoef = calloc((size_t)m + 1, sizeof(gf));
    for (int i = 0; i < n; ++i) { X[i] = px[i]; Y[i] = py[i]; perm[i] = i; }

    for (int ww = 0; ww <= m; ++ww) if (is_member(ww)) fcoef[ww] = (gf)(rnd32() & MASK);
    { int nz = 0; for (int ww = 0; ww <= m; ++ww) nz |= fcoef[ww] != 0; if (!nz) fcoef[0] = 1; }
    eval_code(c, fcoef, m, X, Y, n);
    memcpy(r, c, (size_t)n * sizeof(gf));
    print_codeword("ORIGINAL CODEWORD", c, n);
    shuffle_int(perm, n);
    for (int z = 0; z < w; ++z) {
        int p = perm[z];
        gf delta = rndgf_nonzero();
        e[p] = delta; r[p] ^= delta;
    }

    printf("Curve: y^64+y=x^5 over GF(4096), genus %d, affine points=%d (+ Q_inf)\n", GENUS, npoints);
    printf("AG code: C_L(D,%d Q_inf), dimension k=%d, N=%d (k/N=%.3f)\n", m, k, n, (double)k / n);
    printf("designed distance >= %d, guaranteed t=%d, injected error weight=%d, seed=%u\n",
           n - m, tguar, w, seed);
#ifdef _OPENMP
    printf("threads=%d\n", omp_get_max_threads());
#endif
    double t1 = now();

    int wmax = n + m + 800;
    gf *Lam = malloc((size_t)(wmax + 1) * sizeof(gf)), *Nn = malloc((size_t)(wmax + 1) * sizeof(gf));
    gf *frec = calloc((size_t)m + 1, sizeof(gf));
    int wdeg = 0;
    int ok = interpolate(r, X, Y, n, m, Lam, Nn, wmax, &wdeg);
    double t2 = now();
    if (ok) ok = divide_R(Lam, Nn, wmax, m, frec);
    double t3 = now();

    printf("time: setup %.2fs, interpolation %.2fs, division %.2fs\n", t1 - t0, t2 - t1, t3 - t2);
    printf("min weighted degree of (Lambda,N) = %d\n", wdeg);
    if (!ok) {
        printf("DECODER: FAIL (N is not divisible by Lambda; too many errors?)\n");
        return 1;
    }
    gf *cr = calloc((size_t)n, sizeof(gf));
    eval_code(cr, frec, m, X, Y, n);
    int recovered_w = 0, mismatch = 0, coeff_bad = 0;
    for (int i = 0; i < n; ++i) {
        ehat[i] = r[i] ^ cr[i];
        if (ehat[i]) ++recovered_w;
        if (ehat[i] != e[i]) ++mismatch;
    }
    for (int ww = 0; ww <= m; ++ww) if (frec[ww] != fcoef[ww]) ++coeff_bad;

    //printf("recovered error weight=%d\n", recovered_w);
    //printf("error-vector differing coordinates=%d\n", mismatch);
    //printf("coefficient match (%d coefficients differ): %s\n", coeff_bad, coeff_bad == 0 ? "PASS" : "FAIL");
    //printf("FULL ERROR VECTOR MATCH: %s\n", mismatch == 0 ? "PASS" : "FAIL");

    printf("\n========== ERROR VECTOR SUMMARY ==========\n");
    printf("Injected error weight : %d\n", w);
    printf("Recovered error weight: %d\n", recovered_w);
    printf("Different coordinates : %d\n", mismatch);

    printf("Coefficient match (%d differences): %s\n",
           coeff_bad, coeff_bad == 0 ? "PASS" : "FAIL");

    printf("FULL ERROR VECTOR MATCH: %s\n",
           mismatch == 0 ? "PASS" : "FAIL");

    /* Original error vector injected into the received word. */
    print_error_vector("ORIGINAL INJECTED ERROR VECTOR E", e, n);

    /* Error vector reconstructed from the decoded codeword. */
    print_error_vector("RECOVERED ERROR VECTOR E_hat", ehat, n);


    FILE *fp = fopen("recovered_error.txt", "w");
    if (!fp) { perror("recovered_error.txt"); return 2; }
    for (int i = 0; i < n; ++i) fprintf(fp, "%d %03x %03x\n", i, ehat[i], e[i]);
    fclose(fp);
    printf("wrote recovered_error.txt (index recovered_E original_E)\n");
    return mismatch == 0 ? 0 : 1;
}
