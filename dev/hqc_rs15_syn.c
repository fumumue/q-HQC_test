/*
 * hqc_rs15_syn.c : シンドローム版HQC(分割配置)の実験プログラム
 *
 *   体 GF(2^15)、RS符号の検査行列 H (R=n-k_c 行, n=N1+N2 列), 環 R=F_q[X]/(X^N-1)
 *   誤りベクトル E = ( 前半 N1 座標: x*r2+y*r1+e (ノイズ) | 後半 N2 座標: 平文mを疎に載せる )
 *
 *   鍵   : h(密), x,y(疎, 重みw), s = x + h*y            pk=(h,s) sk=(x,y)
 *   暗号 : (r1,r2,e,位置)=PRNG(m,h)
 *          u = r1 + h*r2
 *          z = trunc_N1( s*r2 + e ),  f = 後半N2座標に重みWFで m_i+1 を載せた疎ベクトル
 *          g = H * (z | f)                (シンドローム, R記号)       暗号文 c=(u,g)
 *   復号 : g - H*(trunc_N1(u*y) | 0) = H*(ノイズ | f) = 重みt以下の誤りのシンドローム
 *          -> BM + Chien + Forney で E を復元 -> 後半の誤り(位置昇順)から m_i = 値-1
 *          再暗号化して (u,g) と一致を確認(FO風)
 *   平文記号は 0..32766 (値は m+1 ∈ F_q^* なので 0 でも誤り位置が消えない)
 *
 * 注意: PRNGは試験用(暗号学的ハッシュではない)。本番ではSHAKE等に置換すること。
 * ビルド: gcc -O2 -o hqc_rs15_syn hqc_rs15_syn.c
 * 使い方: ./hqc_rs15_syn [w=95] [we=95] [N1=31000] [N2=1500] [WF=32] [R=30800] [trials=2]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

#define Q 32768
#define NN 32767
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

/* ---- パラメーター ---- */
static int N, N1, N2, NT, WF, R, W, WE;   /* NT = N1+N2 = 符号長 n */
typedef struct { int w; int *pos; uint16_t *val; } Sp;

static Sp sp_new(int w) { Sp s; s.w = w; s.pos = malloc(sizeof(int) * w); s.val = malloc(sizeof(uint16_t) * w); return s; }
static void sp_free(Sp *s) { free(s->pos); free(s->val); }
static void sp_sample(Sp *s, int w, int range) {
    char *used = calloc(range, 1);
    for (int i = 0; i < w; i++) {
        int p; do p = rnd64() % range; while (used[p]);
        used[p] = 1; s->pos[i] = p; s->val[i] = rndnz();
    }
    free(used);
}
static void sp_to_dense(const Sp *a, uint16_t *out) {
    memset(out, 0, sizeof(uint16_t) * N);
    for (int i = 0; i < a->w; i++) out[a->pos[i]] ^= a->val[i];
}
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
static uint16_t *H, *S_;
static Sp X_, Y_;
static void keygen(void) {
    H = malloc(sizeof(uint16_t) * N); S_ = malloc(sizeof(uint16_t) * N);
    for (int i = 0; i < N; i++) H[i] = rndsym();
    X_ = sp_new(W); Y_ = sp_new(W);
    sp_sample(&X_, W, N); sp_sample(&Y_, W, N);
    sp_to_dense(&X_, S_);
    sp_mul_acc(&Y_, H, S_);
}

/* ---- RS検査行列によるシンドローム S_j = sum_i V_i alpha^{ij}, j=1..R ---- */
static void syndromes(const uint16_t *V, int len, uint16_t *S) {
    for (int j = 1; j <= R; j++) {
        uint16_t acc = 0;
        for (int i = len - 1; i >= 0; i--) {
            if (acc) acc = EXP[LOG[acc] + j];
            acc ^= V[i];
        }
        S[j - 1] = acc;
    }
}

static int cmpint(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }

/* ---- 暗号化 (m: WF記号, 各 0..32766) ---- */
static void encrypt(const uint16_t *m, uint16_t *u, uint16_t *g) {
    uint64_t sd = 1469598103934665603ULL;
    for (int i = 0; i < WF; i++) { sd ^= m[i]; sd *= 1099511628211ULL; }
    for (int i = 0; i < 64 && i < N; i++) { sd ^= H[i]; sd *= 1099511628211ULL; }
    rs = sd;
    Sp r1 = sp_new(W), r2 = sp_new(W), e = sp_new(WE), fp = sp_new(WF);
    sp_sample(&r1, W, N); sp_sample(&r2, W, N); sp_sample(&e, WE, N);
    sp_sample(&fp, WF, N2);                       /* 後半の位置(ランダム) */
    qsort(fp.pos, WF, sizeof(int), cmpint);       /* 位置昇順に m_i を割り当て */
    uint16_t *z = calloc(N, sizeof(uint16_t));
    sp_to_dense(&r1, u);
    sp_mul_acc(&r2, H, u);                        /* u = r1 + h*r2 */
    sp_mul_acc(&r2, S_, z);                       /* z = s*r2 */
    for (int i = 0; i < e.w; i++) z[e.pos[i]] ^= e.val[i];
    syndromes(z, N1, g);                          /* H1 * trunc(z) */
    for (int i = 0; i < WF; i++) {                /* + H2 * f */
        uint16_t val = m[i] + 1; int p = N1 + fp.pos[i];
        for (int j = 1; j <= R; j++) g[j - 1] ^= mul(val, EXP[(int)(((long)p * j) % NN)]);
    }
    free(z); sp_free(&r1); sp_free(&r2); sp_free(&e); sp_free(&fp);
}

/* ---- シンドロームからの復号 (BM+Chien+Forney). 戻り値: 誤り数 or -1 ---- */
static int syn_decode(uint16_t *S, int *loc, uint16_t *val) {
    int T2 = R, t = R / 2;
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
    int *nz = malloc(sizeof(int) * (L + 1)), nnz = 0, *lt = malloc(sizeof(int) * (L + 1));
    for (int j = 0; j <= L; j++) if (C[j]) { nz[nnz] = j; lt[nnz] = LOG[C[j]]; nnz++; }
    int nloc = 0;
    for (int i = 0; i < NN; i++) {
        uint16_t sum = 0;
        for (int q = 0; q < nnz; q++) {
            sum ^= EXP[lt[q]];
            int x = lt[q] - nz[q]; if (x < 0) x += NN; lt[q] = x;
        }
        if (!sum) { if (i >= NT || nloc >= L) { nloc = -1; break; } loc[nloc++] = i; }
    }
    free(nz); free(lt);
    if (nloc != L) goto done;
    uint16_t *Om = calloc(L + 1, 2);
    for (int k = 0; k < L; k++) {
        uint16_t a = 0;
        for (int j = 0; j <= k; j++) if (C[j] && S[k - j]) a ^= mul(C[j], S[k - j]);
        Om[k] = a;
    }
    for (int q = 0; q < L; q++) {
        int i = loc[q];
        uint16_t xi = EXP[(NN - i) % NN], num = 0;
        for (int k = L - 1; k >= 0; k--) num = mul(num, xi) ^ Om[k];
        uint16_t x2 = mul(xi, xi), den = 0;
        int top = (L % 2) ? L : L - 1;
        for (int j = top; j >= 1; j -= 2) den = mul(den, x2) ^ C[j];
        if (!den) { free(Om); goto done; }
        val[q] = mul(num, inv(den));
    }
    free(Om);
    ret = L;
done:
    free(C); free(B); free(Tm);
    return ret;
}

/* ---- 復号 ---- */
static int decrypt(const uint16_t *u, const uint16_t *g, uint16_t *m, int *nerr, int *ntail) {
    uint16_t *uy = calloc(N, 2);
    sp_mul_acc(&Y_, u, uy);
    uint16_t *S = malloc(2 * R), *Sy = malloc(2 * R);
    syndromes(uy, N1, Sy);
    for (int j = 0; j < R; j++) S[j] = g[j] ^ Sy[j];
    free(uy); free(Sy);
    int *loc = malloc(sizeof(int) * (R / 2 + 2)); uint16_t *val = malloc(2 * (R / 2 + 2));
    int L = syn_decode(S, loc, val);
    free(S);
    if (L < 0) { free(loc); free(val); return 0; }
    *nerr = L;
    int cnt = 0; int *tp = malloc(sizeof(int) * (L + 1)); uint16_t *tv = malloc(2 * (L + 1));
    for (int q = 0; q < L; q++) if (loc[q] >= N1) { tp[cnt] = loc[q]; tv[cnt] = val[q]; cnt++; }
    *ntail = cnt;
    int ok = (cnt == WF);
    if (ok) {
        /* 位置昇順に整列(locはChien順=昇順だが念のため) */
        for (int a = 0; a < cnt; a++) for (int b = a + 1; b < cnt; b++) if (tp[b] < tp[a]) {
            int p = tp[a]; tp[a] = tp[b]; tp[b] = p; uint16_t v = tv[a]; tv[a] = tv[b]; tv[b] = v; }
        for (int i = 0; i < WF; i++) m[i] = tv[i] - 1;
    }
    free(loc); free(val); free(tp); free(tv);
    if (!ok) return 0;
    uint16_t *u2 = malloc(2 * N), *g2 = malloc(2 * R);
    encrypt(m, u2, g2);
    int same = !memcmp(u, u2, 2 * N) && !memcmp(g, g2, 2 * R);
    free(u2); free(g2);
    return same;
}

/* ---- N の自動選択: 素数 N>=N1 で ord_N(q)=N-1 ---- */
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
    W = argc > 1 ? atoi(argv[1]) : 95;
    WE = argc > 2 ? atoi(argv[2]) : 95;
    N1 = argc > 3 ? atoi(argv[3]) : 31000;
    N2 = argc > 4 ? atoi(argv[4]) : 1500;
    WF = argc > 5 ? atoi(argv[5]) : 32;
    R = argc > 6 ? atoi(argv[6]) : 30800;
    int trials = argc > 7 ? atoi(argv[7]) : 2;
    NT = N1 + N2;
    if (NT > NN) { fprintf(stderr, "N1+N2 must be <= %d\n", NN); return 1; }
    if (R > N1) fprintf(stderr, "warning: R > N1 (H1 not full rank -> masking argument fails)\n");
    gf_init();
    N = N1; while (!good_N(N)) N++;
    double lam = (2.0 * W * W + WE) / N;
    double rho = 1 - __builtin_exp(-lam);
    printf("q=2^15 n=%d (N1=%d noise | N2=%d msg) R=%d t=%d  N=%d w=w_r=%d w_e=%d WF=%d\n",
           NT, N1, N2, R, R / 2, N, W, WE, WF);
    printf("lambda=%.3f rho=%.3f expected noise weight in N1: %.0f  (+WF=%d) vs t=%d\n",
           lam, rho, rho * N1, WF, R / 2);
    rs = 12345; keygen();
    uint16_t *m = malloc(2 * WF), *m2 = malloc(2 * WF), *u = malloc(2 * N), *g = malloc(2 * R);
    int okc = 0;
    for (int tr = 0; tr < trials; tr++) {
        for (int i = 0; i < WF; i++) m[i] = (tr == 0) ? 0 : rnd64() % 32767;   /* trial0 は平文すべて0 */
        clock_t t0 = clock();
        encrypt(m, u, g);
        double te = (double)(clock() - t0) / CLOCKS_PER_SEC;
        t0 = clock();
        int nerr = -1, ntail = -1;
        memset(m2, 0, 2 * WF);
        int ok = decrypt(u, g, m2, &nerr, &ntail);
        double td = (double)(clock() - t0) / CLOCKS_PER_SEC;
        int same = ok && !memcmp(m, m2, 2 * WF);
        okc += same;
        printf("trial %d%s: %s  errors=%d tail=%d  enc %.1fs dec %.1fs\n", tr, tr == 0 ? "(m=0)" : "", same ? "OK" : "FAIL", nerr, ntail, te, td);
        fflush(stdout);
    }
    printf("success %d/%d   ciphertext: u=%d + g=%d symbols (=%d bits)\n", okc, trials, N, R, (N + R) * 15);
    return 0;
}
