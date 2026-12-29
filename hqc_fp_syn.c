/*
 * hqc_fp_syn.c : 素体 F_p 版 シンドローム型HQC(分割配置)の実験プログラム
 *
 *   体 F_p (既定 p=20023)、RS符号の検査行列 H : n=p-1, R=N1 行 (S_j = sum_i V_i a^{ij}, j=1..R)
 *   環 R = F_p[X]/(X^N-1), N は素数で ord_N(p)=N-1 になるものを自動選択 (N>=N1)
 *
 *   誤りベクトル E = ( 前半 N1 座標: x*r2 - y*r1 + e (ノイズ) | 後半 N2 座標: 平文を疎に載せる )
 *
 *   鍵   : h(密), x,y(疎, 重みw), s = x + h*y            pk=(h,s) sk=(x,y)
 *   暗号 : (r1,r2,e,位置)=PRNG(m,h)
 *          u = r1 + h*r2
 *          z = trunc_N1( s*r2 + e ),  f = 後半N2座標に重みWFで (m_i+1) を載せた疎ベクトル
 *          g = H * (z | f)                  暗号文 c=(u,g)
 *   復号 : g - H*(trunc_N1(u*y) | 0) = H*(x*r2 - y*r1 + e | f)  -> BM+Chien+Forney -> m_i = 値-1
 *          再暗号化して (u,g) と一致を確認(FO風)
 *   平文記号は 0..p-2 (値は m+1 なので 0 でも誤り位置が消えない)
 *
 * 注意: PRNGは試験用(暗号学的ハッシュではない)。本番ではSHAKE等に置換すること。
 * ビルド: gcc -O2 -o hqc_fp_syn hqc_fp_syn.c
 * 使い方: ./hqc_fp_syn [p=20023] [w=77] [we=77] [N1=20004] [WF=18] [trials=2]
 *         (R=N1, n=p-1, N2=n-N1)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <math.h>

typedef uint32_t u32;
static u32 P, NN;            /* NN = P-1 = 符号長 n */
static u32 *EXP, *LOG;

static int is_prime(long n) { if (n < 2) return 0; for (long d = 2; d * d <= n; d++) if (n % d == 0) return 0; return 1; }
static long pw(long a, long e, long m) { long r = 1; a %= m; while (e) { if (e & 1) r = r * a % m; a = a * a % m; e >>= 1; } return r; }

static void gf_init(void) {
    NN = P - 1;
    /* 原始根を探す */
    long f = NN; long pf[32]; int np = 0;
    for (long q = 2; q * q <= f; q++) if (f % q == 0) { pf[np++] = q; while (f % q == 0) f /= q; }
    if (f > 1) pf[np++] = f;
    u32 g = 2;
    for (;; g++) {
        int ok = 1;
        for (int i = 0; i < np; i++) if (pw(g, NN / pf[i], P) == 1) { ok = 0; break; }
        if (ok) break;
    }
    EXP = malloc(sizeof(u32) * (2 * NN + 2)); LOG = calloc(P, sizeof(u32));
    u32 x = 1;
    for (u32 i = 0; i < NN; i++) { EXP[i] = x; LOG[x] = i; x = (u32)((uint64_t)x * g % P); }
    for (u32 i = NN; i < 2 * NN + 2; i++) EXP[i] = EXP[i - NN];
}
static inline u32 add(u32 a, u32 b) { u32 s = a + b; return s >= P ? s - P : s; }
static inline u32 sub(u32 a, u32 b) { return a >= b ? a - b : a + P - b; }
static inline u32 neg(u32 a) { return a ? P - a : 0; }
static inline u32 mul(u32 a, u32 b) { return (a && b) ? EXP[LOG[a] + LOG[b]] : 0; }
static inline u32 inv(u32 a) { return EXP[NN - LOG[a]]; }

/* ---- 試験用PRNG(splitmix64) ---- */
static uint64_t rs;
static uint64_t rnd64(void) {
    uint64_t z = (rs += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static u32 rndsym(void) { return rnd64() % P; }
static u32 rndnz(void) { return 1 + rnd64() % (P - 1); }

/* ---- パラメーター ---- */
static int N, N1, N2, NT, WF, R, W, WE;
typedef struct { int w; int *pos; u32 *val; } Sp;
static Sp sp_new(int w) { Sp s; s.w = w; s.pos = malloc(sizeof(int) * w); s.val = malloc(sizeof(u32) * w); return s; }
static void sp_free(Sp *s) { free(s->pos); free(s->val); }
static void sp_sample(Sp *s, int w, int range) {
    char *used = calloc(range, 1);
    for (int i = 0; i < w; i++) {
        int p; do p = rnd64() % range; while (used[p]);
        used[p] = 1; s->pos[i] = p; s->val[i] = rndnz();
    }
    free(used);
}
static void sp_to_dense(const Sp *a, u32 *out) {
    memset(out, 0, sizeof(u32) * N);
    for (int i = 0; i < a->w; i++) out[a->pos[i]] = add(out[a->pos[i]], a->val[i]);
}
static void sp_mul_acc(const Sp *a, const u32 *d, u32 *out) {   /* out += a*d */
    for (int t = 0; t < a->w; t++) {
        int p = a->pos[t]; u32 lv = LOG[a->val[t]];
        for (int i = 0; i < N; i++) {
            if (!d[i]) continue;
            int j = i + p; if (j >= N) j -= N;
            out[j] = add(out[j], EXP[LOG[d[i]] + lv]);
        }
    }
}

/* ---- 鍵 ---- */
static u32 *H, *S_;
static Sp X_, Y_;
static void keygen(void) {
    H = malloc(sizeof(u32) * N); S_ = malloc(sizeof(u32) * N);
    for (int i = 0; i < N; i++) H[i] = rndsym();
    X_ = sp_new(W); Y_ = sp_new(W);
    sp_sample(&X_, W, N); sp_sample(&Y_, W, N);
    sp_to_dense(&X_, S_);
    sp_mul_acc(&Y_, H, S_);                    /* s = x + h*y */
}

/* ---- シンドローム S_j = sum_i V_i a^{ij}, j=1..R ---- */
static void syndromes(const u32 *V, int len, u32 *S) {
    for (int j = 1; j <= R; j++) {
        u32 acc = 0;
        for (int i = len - 1; i >= 0; i--) {
            if (acc) acc = EXP[LOG[acc] + j];
            acc = add(acc, V[i]);
        }
        S[j - 1] = acc;
    }
}
static int cmpint(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }

/* ---- 暗号化 (m: WF記号, 各 0..p-2) ---- */
static void encrypt(const u32 *m, u32 *u, u32 *g) {
    uint64_t sd = 1469598103934665603ULL;
    for (int i = 0; i < WF; i++) { sd ^= m[i]; sd *= 1099511628211ULL; }
    for (int i = 0; i < 64 && i < N; i++) { sd ^= H[i]; sd *= 1099511628211ULL; }
    rs = sd;
    Sp r1 = sp_new(W), r2 = sp_new(W), e = sp_new(WE), fp = sp_new(WF);
    sp_sample(&r1, W, N); sp_sample(&r2, W, N); sp_sample(&e, WE, N);
    sp_sample(&fp, WF, N2);
    qsort(fp.pos, WF, sizeof(int), cmpint);
    u32 *z = calloc(N, sizeof(u32));
    sp_to_dense(&r1, u);
    sp_mul_acc(&r2, H, u);                      /* u = r1 + h*r2 */
    sp_mul_acc(&r2, S_, z);                     /* z = s*r2 */
    for (int i = 0; i < e.w; i++) z[e.pos[i]] = add(z[e.pos[i]], e.val[i]);
    syndromes(z, N1, g);                        /* H1 * trunc(z) */
    for (int i = 0; i < WF; i++) {              /* + H2 * f */
        u32 val = m[i] + 1; int p = N1 + fp.pos[i];
        for (int j = 1; j <= R; j++) g[j - 1] = add(g[j - 1], mul(val, EXP[(int)(((long)p * j) % NN)]));
    }
    free(z); sp_free(&r1); sp_free(&r2); sp_free(&e); sp_free(&fp);
}

/* ---- シンドロームからの復号 (BM+Chien+Forney). 戻り値: 誤り数 or -1 ---- */
static int syn_decode(u32 *S, int *loc, u32 *val) {
    int T2 = R, t = R / 2;
    u32 *C = calloc(T2 + 2, 4), *B = calloc(T2 + 2, 4), *Tm = calloc(T2 + 2, 4);
    C[0] = 1; B[0] = 1;
    int L = 0, mm = 1; u32 b = 1;
    for (int n = 0; n < T2; n++) {
        u32 d = S[n];
        for (int i = 1; i <= L; i++) if (C[i] && S[n - i]) d = add(d, mul(C[i], S[n - i]));
        if (!d) { mm++; continue; }
        u32 coef = mul(d, inv(b));
        if (2 * L <= n) {
            memcpy(Tm, C, sizeof(u32) * (T2 + 2));
            for (int i = 0; i + mm <= T2 + 1; i++) if (B[i]) C[i + mm] = sub(C[i + mm], mul(coef, B[i]));
            L = n + 1 - L; memcpy(B, Tm, sizeof(u32) * (T2 + 2)); b = d; mm = 1;
        } else {
            for (int i = 0; i + mm <= T2 + 1; i++) if (B[i]) C[i + mm] = sub(C[i + mm], mul(coef, B[i]));
            mm++;
        }
    }
    int ret = -1;
    if (L > t) goto done;
    int *nz = malloc(sizeof(int) * (L + 1)), nnz = 0; u32 *lt = malloc(sizeof(u32) * (L + 1));
    for (int j = 0; j <= L; j++) if (C[j]) { nz[nnz] = j; lt[nnz] = LOG[C[j]]; nnz++; }
    int nloc = 0;
    for (u32 i = 0; i < NN; i++) {
        u32 sum = 0;
        for (int q = 0; q < nnz; q++) {
            sum = add(sum, EXP[lt[q]]);
            long x = (long)lt[q] - nz[q]; if (x < 0) x += NN; lt[q] = (u32)x;
        }
        if (!sum) { if ((int)i >= NT || nloc >= L) { nloc = -1; break; } loc[nloc++] = i; }
    }
    free(nz); free(lt);
    if (nloc != L) goto done;
    u32 *Om = calloc(L + 1, 4);
    for (int k = 0; k < L; k++) {
        u32 a = 0;
        for (int j = 0; j <= k; j++) if (C[j] && S[k - j]) a = add(a, mul(C[j], S[k - j]));
        Om[k] = a;
    }
    u32 *D = calloc(L + 1, 4);                  /* Lambda' の係数: D[j-1] = j*C[j] */
    for (int j = 1; j <= L; j++) D[j - 1] = mul(j % P, C[j]);
    for (int q = 0; q < L; q++) {
        int i = loc[q];
        u32 xi = EXP[(NN - i) % NN], num = 0, den = 0;
        for (int k = L - 1; k >= 0; k--) num = add(mul(num, xi), Om[k]);
        for (int k = L - 1; k >= 0; k--) den = add(mul(den, xi), D[k]);
        if (!den) { free(Om); free(D); goto done; }
        val[q] = neg(mul(num, inv(den)));       /* e_i = -Omega/Lambda' */
    }
    free(Om); free(D);
    ret = L;
done:
    free(C); free(B); free(Tm);
    return ret;
}

/* ---- 復号 ---- */
static int decrypt(const u32 *u, const u32 *g, u32 *m, int *nerr, int *ntail) {
    u32 *uy = calloc(N, 4);
    sp_mul_acc(&Y_, u, uy);
    u32 *S = malloc(4 * R), *Sy = malloc(4 * R);
    syndromes(uy, N1, Sy);
    for (int j = 0; j < R; j++) S[j] = sub(g[j], Sy[j]);
    free(uy); free(Sy);
    int *loc = malloc(sizeof(int) * (R / 2 + 2)); u32 *val = malloc(4 * (R / 2 + 2));
    int L = syn_decode(S, loc, val);
    free(S);
    if (L < 0) { free(loc); free(val); return 0; }
    *nerr = L;
    int cnt = 0; int *tp = malloc(sizeof(int) * (L + 1)); u32 *tv = malloc(4 * (L + 1));
    for (int q = 0; q < L; q++) if (loc[q] >= N1) { tp[cnt] = loc[q]; tv[cnt] = val[q]; cnt++; }
    *ntail = cnt;
    int ok = (cnt == WF);
    if (ok) {
        for (int a = 0; a < cnt; a++) for (int b = a + 1; b < cnt; b++) if (tp[b] < tp[a]) {
            int p = tp[a]; tp[a] = tp[b]; tp[b] = p; u32 v = tv[a]; tv[a] = tv[b]; tv[b] = v; }
        for (int i = 0; i < WF; i++) m[i] = tv[i] - 1;
    }
    free(loc); free(val); free(tp); free(tv);
    if (!ok) return 0;
    u32 *u2 = malloc(4 * N), *g2 = malloc(4 * R);
    encrypt(m, u2, g2);
    int same = !memcmp(u, u2, 4 * N) && !memcmp(g, g2, 4 * R);
    free(u2); free(g2);
    return same;
}

/* ---- N の自動選択: 素数 N>=N1 で ord_N(p)=N-1 ---- */
static int good_N(long n) {
    if (!is_prime(n) || n == (long)P) return 0;
    long m = n - 1, f = m;
    for (long q = 2; q * q <= f; q++) if (f % q == 0) {
        if (pw(P, m / q, n) == 1) return 0;
        while (f % q == 0) f /= q;
    }
    if (f > 1 && pw(P, m / f, n) == 1) return 0;
    return 1;
}

int main(int argc, char **argv) {
    P = argc > 1 ? (u32)atol(argv[1]) : 20023;
    W = argc > 2 ? atoi(argv[2]) : 77;
    WE = argc > 3 ? atoi(argv[3]) : 77;
    N1 = argc > 4 ? atoi(argv[4]) : 20004;
    WF = argc > 5 ? atoi(argv[5]) : 18;
    int trials = argc > 6 ? atoi(argv[6]) : 2;
    if (!is_prime(P)) { fprintf(stderr, "p must be prime\n"); return 1; }
    gf_init();
    NT = NN; N2 = NT - N1; R = N1;
    if (N2 < WF) { fprintf(stderr, "N2=%d < WF=%d\n", N2, WF); return 1; }
    N = N1; while (!good_N(N)) N++;
    double lam = (2.0 * W * W + WE) / N, rho = 1 - exp(-lam);
    printf("p=%u n=%d (N1=%d noise | N2=%d msg) R=%d t=%d  N=%d w=w_r=%d w_e=%d WF=%d\n", P, NT, N1, N2, R, R / 2, N, W, WE, WF);
    printf("lambda=%.3f rho=%.3f expected noise weight in N1: %.0f (+WF=%d) vs t=%d\n", lam, rho, rho * N1, WF, R / 2);
    rs = 12345; keygen();
    u32 *m = malloc(4 * WF), *m2 = malloc(4 * WF), *u = malloc(4 * N), *g = malloc(4 * R);
    int okc = 0;
    for (int tr = 0; tr < trials; tr++) {
        for (int i = 0; i < WF; i++) m[i] = (tr == 0) ? 0 : rnd64() % (P - 1);   /* trial0 は平文すべて0 */
        clock_t t0 = clock();
        encrypt(m, u, g);
        double te = (double)(clock() - t0) / CLOCKS_PER_SEC;
        t0 = clock();
        int nerr = -1, ntail = -1;
        memset(m2, 0, 4 * WF);
        int ok = decrypt(u, g, m2, &nerr, &ntail);
        double td = (double)(clock() - t0) / CLOCKS_PER_SEC;
        int same = ok && !memcmp(m, m2, 4 * WF);
        okc += same;
        printf("trial %d%s: %s  errors=%d tail=%d  enc %.1fs dec %.1fs\n", tr, tr == 0 ? "(m=0)" : "", same ? "OK" : "FAIL", nerr, ntail, te, td);
        fflush(stdout);
    }
    printf("success %d/%d   ciphertext: u=%d + g=%d symbols (=%.0f bits), message %d symbols (=%.0f bits)\n",
           okc, trials, N, R, (N + R) * log2((double)P), WF, WF * log2((double)(P - 1)));
    return 0;
}
