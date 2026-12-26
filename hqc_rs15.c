/*
 * hqc_rs15.c : HQC型PKE(安全側)の実験プログラム
 *   体 GF(2^15)、外符号 RS[n=32767, k] (評価型・巡回)、環 R=F_q[X]/(X^N-1)
 *   鍵   : h(密), x,y(疎, 重みw), s = x + h*y        pk=(h,s) sk=(x,y)
 *   暗号 : (r1,r2,e)=PRNG(m,h) , u = r1 + h*r2 , v = trunc_n( mG + s*r2 + e )
 *   復号 : v - u*y = mG + (x*r2 + y*r1 + e)  -> BM復号(硬判定) -> m
 *          再暗号化して (u,v) と一致するか確認(FO風)
 * 注意: PRNGは試験用(暗号学的ハッシュではない)。本番ではSHAKE等に置換すること。
 * ビルド: gcc -O2 -o hqc_rs15 hqc_rs15.c
 * 使い方: ./hqc_rs15 [w=100] [we=100] [k=32] [trials=3]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define Q 32768
#define NN 32767 /* q-1 = 符号長 n */
static uint16_t EXP[2 * NN + 2], LOG[Q];

static void gf_init(void) {
    int x = 1;
    for (int i = 0; i < NN; i++) {
        EXP[i] = x; LOG[x] = i;
        x <<= 1;
        if (x & Q) x ^= 0x8003; /* x^15+x+1 */
    }
    if (x != 1) { fprintf(stderr, "not primitive\n"); exit(1); }
    for (int i = NN; i < 2 * NN + 2; i++) EXP[i] = EXP[i - NN];
    LOG[0] = 0;
}
static inline uint16_t mul(uint16_t a, uint16_t b) { return (a && b) ? EXP[LOG[a] + LOG[b]] : 0; }
static inline uint16_t inv(uint16_t a) { return EXP[NN - LOG[a]]; }

/* ---- 試験用PRNG(splitmix64) ---- */
static uint64_t rs;
static uint64_t rnd64(void) {
    uint64_t z = (rs += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static uint16_t rndsym(void) { return rnd64() & 0x7fff; }
static uint16_t rndnz(void) { uint16_t a; do a = rndsym(); while (!a); return a; }

/* ---- 環 R=F_q[X]/(X^N-1) ---- */
static int N, K, W, WE;
typedef struct { int w; int *pos; uint16_t *val; } Sp;

static Sp sp_new(int w) {
    Sp s; s.w = w; s.pos = malloc(sizeof(int) * w); s.val = malloc(sizeof(uint16_t) * w); return s;
}
static void sp_free(Sp *s) { free(s->pos); free(s->val); }
static void sp_sample(Sp *s, int w) {
    char *used = calloc(N, 1);
    for (int i = 0; i < w; i++) {
        int p; do p = rnd64() % N; while (used[p]);
        used[p] = 1; s->pos[i] = p; s->val[i] = rndnz();
    }
    free(used);
}
static void sp_to_dense(const Sp *a, uint16_t *out) {
    memset(out, 0, sizeof(uint16_t) * N);
    for (int i = 0; i < a->w; i++) out[a->pos[i]] ^= a->val[i];
}
/* out ^= a * d  (a疎, d密) */
static void sp_mul_acc(const Sp *a, const uint16_t *d, uint16_t *out) {
    for (int t = 0; t < a->w; t++) {
        int p = a->pos[t], lv = LOG[a->val[t]];
        for (int i = 0; i < N; i++) {
            if (!d[i]) continue;
            int j = i + p; if (j >= N) j -= N;
            out[j] ^= EXP[LOG[d[i]] + lv];
        }
    }
}

/* ---- 鍵 ---- */
static uint16_t *H, *S_;         /* 公開鍵 h, s */
static Sp X_, Y_;                /* 秘密鍵 */

static void keygen(void) {
    H = malloc(sizeof(uint16_t) * N); S_ = malloc(sizeof(uint16_t) * N);
    for (int i = 0; i < N; i++) H[i] = rndsym();
    X_ = sp_new(W); Y_ = sp_new(W);
    sp_sample(&X_, W); sp_sample(&Y_, W);
    sp_to_dense(&X_, S_);
    sp_mul_acc(&Y_, H, S_); /* s = x + h*y */
}

/* ---- RS(評価型) 符号化: c_i = m(alpha^i) ---- */
static void rs_encode(const uint16_t *m, uint16_t *c) {
    for (int i = 0; i < NN; i++) {
        uint16_t acc = 0, a = EXP[i];
        for (int l = K - 1; l >= 0; l--) acc = mul(acc, a) ^ m[l];
        c[i] = acc;
    }
}

/* ---- 暗号化(決定的: 乱数は (m,h) から導出) ---- */
static void encrypt(const uint16_t *m, uint16_t *u, uint16_t *v) {
    uint64_t sd = 1469598103934665603ULL;
    for (int i = 0; i < K; i++) { sd ^= m[i]; sd *= 1099511628211ULL; }
    for (int i = 0; i < 64 && i < N; i++) { sd ^= H[i]; sd *= 1099511628211ULL; }
    rs = sd;
    Sp r1 = sp_new(W), r2 = sp_new(W), e = sp_new(WE);
    sp_sample(&r1, W); sp_sample(&r2, W); sp_sample(&e, WE);
    uint16_t *z = calloc(N, sizeof(uint16_t));
    sp_to_dense(&r1, u);
    sp_mul_acc(&r2, H, u);           /* u = r1 + h*r2 */
    sp_mul_acc(&r2, S_, z);          /* z = s*r2 */
    for (int i = 0; i < e.w; i++) z[e.pos[i]] ^= e.val[i];
    uint16_t *c = malloc(sizeof(uint16_t) * NN);
    rs_encode(m, c);
    for (int i = 0; i < NN; i++) v[i] = c[i] ^ z[i];
    free(c); free(z); sp_free(&r1); sp_free(&r2); sp_free(&e);
}

/* ---- RS復号(BM + Chien + Forney) 戻り値: 訂正した誤り数, 失敗は -1 ---- */
static int rs_decode(uint16_t *r) {
    int T2 = NN - K;              /* 2t */
    int t = T2 / 2;
    uint16_t *S = calloc(T2, sizeof(uint16_t));   /* S[j] = S_{j+1} */
    for (int j = 1; j <= T2; j++) {
        uint16_t acc = 0;
        for (int i = NN - 1; i >= 0; i--) {
            if (acc) acc = EXP[LOG[acc] + j];
            acc ^= r[i];
        }
        S[j - 1] = acc;
    }
    uint16_t *C = calloc(T2 + 2, 2), *B = calloc(T2 + 2, 2), *Tm = calloc(T2 + 2, 2);
    C[0] = 1; B[0] = 1;
    int L = 0, mm = 1; uint16_t b = 1;
    for (int n = 0; n < T2; n++) {
        uint16_t d = S[n];
        for (int i = 1; i <= L; i++) if (C[i] && S[n - i]) d ^= mul(C[i], S[n - i]);
        if (!d) { mm++; continue; }
        uint16_t coef = mul(d, inv(b));
        if (2 * L <= n) {
            memcpy(Tm, C, sizeof(uint16_t) * (T2 + 2));
            for (int i = 0; i + mm <= T2 + 1; i++) if (B[i]) C[i + mm] ^= mul(coef, B[i]);
            L = n + 1 - L; memcpy(B, Tm, sizeof(uint16_t) * (T2 + 2)); b = d; mm = 1;
        } else {
            for (int i = 0; i + mm <= T2 + 1; i++) if (B[i]) C[i + mm] ^= mul(coef, B[i]);
            mm++;
        }
    }
    int ret = -1;
    if (L > t) goto done;
    /* Chien: Lambda(alpha^{-i}) = 0 */
    int *nz = malloc(sizeof(int) * (L + 1)), nnz = 0;
    int *lt = malloc(sizeof(int) * (L + 1));
    for (int j = 0; j <= L; j++) if (C[j]) { nz[nnz] = j; lt[nnz] = LOG[C[j]]; nnz++; }
    int *loc = malloc(sizeof(int) * (L + 1)), nloc = 0;
    for (int i = 0; i < NN; i++) {
        uint16_t sum = 0;
        for (int q = 0; q < nnz; q++) {
            sum ^= EXP[lt[q]];
            int x = lt[q] - nz[q]; if (x < 0) x += NN; lt[q] = x;
        }
        if (!sum) { if (nloc < L) loc[nloc] = i; nloc++; }
    }
    if (nloc != L) { free(nz); free(lt); free(loc); goto done; }
    /* Omega = S*Lambda mod x^L */
    uint16_t *Om = calloc(L + 1, 2);
    for (int k = 0; k < L; k++) {
        uint16_t a = 0;
        for (int j = 0; j <= k; j++) if (C[j] && S[k - j]) a ^= mul(C[j], S[k - j]);
        Om[k] = a;
    }
    for (int q = 0; q < L; q++) {
        int i = loc[q];
        uint16_t xi = EXP[(NN - i) % NN];          /* X^{-1} */
        uint16_t num = 0;
        for (int k = L - 1; k >= 0; k--) num = mul(num, xi) ^ Om[k];
        uint16_t x2 = mul(xi, xi), den = 0;        /* Lambda' = sum_{j odd} C_j x^{j-1} */
        int top = (L % 2) ? L : L - 1;
        for (int j = top; j >= 1; j -= 2) den = mul(den, x2) ^ C[j];
        if (!den) { free(Om); free(nz); free(lt); free(loc); goto done; }
        r[i] ^= mul(num, inv(den));
    }
    free(Om); free(nz); free(lt); free(loc);
    ret = L;
done:
    free(S); free(C); free(B); free(Tm);
    return ret;
}

/* ---- 復号 ---- */
static int decrypt(const uint16_t *u, const uint16_t *v, uint16_t *m, int *nerr) {
    uint16_t *uy = calloc(N, 2);
    sp_mul_acc(&Y_, u, uy);
    uint16_t *r = malloc(sizeof(uint16_t) * NN);
    for (int i = 0; i < NN; i++) r[i] = v[i] ^ uy[i];
    free(uy);
    int L = rs_decode(r);
    if (L < 0) { free(r); return 0; }
    *nerr = L;
    for (int l = 0; l < K; l++) {          /* m_l = sum_i c_i alpha^{-il} */
        uint16_t acc = 0, a = EXP[(NN - l) % NN];
        for (int i = NN - 1; i >= 0; i--) acc = mul(acc, a) ^ r[i];
        m[l] = acc;
    }
    free(r);
    /* FO風 再暗号化チェック */
    uint16_t *u2 = malloc(2 * N), *v2 = malloc(2 * NN);
    encrypt(m, u2, v2);
    int ok = !memcmp(u, u2, 2 * N) && !memcmp(v, v2, 2 * NN);
    free(u2); free(v2);
    return ok;
}

/* ---- N の自動選択: 素数 N>=n で ord_N(q)=N-1 (X^N-1=(X-1)*既約) ---- */
static long pw(long a, long e, long m) { long r = 1; a %= m; while (e) { if (e & 1) r = r * a % m; a = a * a % m; e >>= 1; } return r; }
static int is_prime(long n) { if (n < 2) return 0; for (long d = 2; d * d <= n; d++) if (n % d == 0) return 0; return 1; }
static int good_N(long n) {
    if (!is_prime(n)) return 0;
    long m = n - 1, f = m;
    for (long p = 2; p * p <= f; p++) if (f % p == 0) {
        if (pw(Q, m / p, n) == 1) return 0;
        while (f % p == 0) f /= p;
    }
    if (f > 1 && pw(Q, m / f, n) == 1) return 0;
    return 1;
}

int main(int argc, char **argv) {
    W = argc > 1 ? atoi(argv[1]) : 100;
    WE = argc > 2 ? atoi(argv[2]) : 100;
    K = argc > 3 ? atoi(argv[3]) : 32;
    int trials = argc > 4 ? atoi(argv[4]) : 3;
    gf_init();
    N = NN; while (!good_N(N)) N++;
    double lam = (2.0 * W * W + WE) / N;
    printf("q=2^15 n=%d k=%d t=%d N=%d w=w_r=%d w_e=%d  lambda=%.3f\n", NN, K, (NN - K) / 2, N, W, WE, lam);
    rs = 12345; keygen();
    uint16_t *m = malloc(2 * K), *m2 = malloc(2 * K), *u = malloc(2 * N), *v = malloc(2 * NN);
    int okc = 0;
    for (int tr = 0; tr < trials; tr++) {
        for (int i = 0; i < K; i++) m[i] = (tr == 0) ? 0 : rndsym();   /* trial0 は平文0 */
        clock_t t0 = clock();
        encrypt(m, u, v);
        double te = (double)(clock() - t0) / CLOCKS_PER_SEC;
        t0 = clock();
        int nerr = -1;
        int ok = decrypt(u, v, m2, &nerr);
        double td = (double)(clock() - t0) / CLOCKS_PER_SEC;
        int same = ok && !memcmp(m, m2, 2 * K);
        okc += same;
        printf("trial %d%s: %s  corrected=%d  enc %.2fs dec %.2fs\n", tr, tr == 0 ? "(m=0)" : "", same ? "OK" : "FAIL", nerr, te, td);
        fflush(stdout);
    }
    printf("success %d/%d\n", okc, trials);
    return 0;
}
