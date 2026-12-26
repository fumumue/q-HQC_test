/*
 * hqc_rs_p32749.c : シンドローム版HQC(分割配置)の素体 GF(32749) バージョン
 *
 *   体 GF(32749)、RS符号の検査行列 H (R=n-k_c 行, n=N1+N2 列), 環 R=F_p[X]/(X^N-1)
 *   誤りベクトル E = ( 前半 N1 座標: x*r2+y*r1+e (ノイズ) | 後半 N2 座標: 平文mを疎に載せる )
 *
 *   ビルド: gcc -O3 -march=native -fopenmp -o hqc_rs_p32749 hqc_rs_p32749.c
 *   使い方: ./hqc_rs_p32749 [w=95] [we=95] [N1=31000] [N2=1500] [WF=32] [R=30800] [trials=2]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <omp.h>

#define P 32749
#define NN (P - 1)   /* 乗法群の位数 32748 */
static uint16_t EXP[2 * NN + 4], LOG[P];

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* 素体 GF(P) の原始根を自動探索して EXP/LOG テーブルを作成 */
static int find_primitive_root(int p) {
    int phi = p - 1;
    int factors[32], nf = 0;
    int tmp = phi;
    for (int d = 2; d * d <= tmp; d++) {
        if (tmp % d == 0) {
            factors[nf++] = d;
            while (tmp % d == 0) tmp /= d;
        }
    }
    if (tmp > 1) factors[nf++] = tmp;
    for (int g = 2; g < p; g++) {
        int ok = 1;
        for (int i = 0; i < nf; i++) {
            long r = 1, a = g, e = phi / factors[i];
            while (e) {
                if (e & 1) r = (r * a) % p;
                a = (a * a) % p;
                e >>= 1;
            }
            if (r == 1) { ok = 0; break; }
        }
        if (ok) return g;
    }
    return -1;
}

static void gf_init(void) {
    int alpha = find_primitive_root(P);
    if (alpha < 0) { fprintf(stderr, "primitive root not found\n"); exit(1); }
    int x = 1;
    for (int i = 0; i < NN; i++) {
        EXP[i] = (uint16_t)x;
        LOG[x] = (uint16_t)i;
        x = (int)(((long)x * alpha) % P);
    }
    if (x != 1) { fprintf(stderr, "not primitive\n"); exit(1); }
    for (int i = NN; i < 2 * NN + 4; i++) EXP[i] = EXP[i - NN];
    LOG[0] = 0;
}

static inline uint16_t add(uint16_t a, uint16_t b) {
    int s = (int)a + (int)b;
    return (uint16_t)(s >= P ? s - P : s);
}
static inline uint16_t sub(uint16_t a, uint16_t b) {
    int s = (int)a - (int)b;
    return (uint16_t)(s < 0 ? s + P : s);
}
static inline uint16_t neg(uint16_t a) {
    return (uint16_t)(a ? P - a : 0);
}
static inline uint16_t mul(uint16_t a, uint16_t b) {
    return (a && b) ? EXP[(int)LOG[a] + (int)LOG[b]] : 0;
}
static inline uint16_t inv(uint16_t a) {
    return EXP[NN - LOG[a]];
}

/* ---- 試験用PRNG (splitmix64) ---- */
static uint64_t rs;
static uint64_t rnd64(void) {
    uint64_t z = (rs += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}
static uint16_t rndsym(void) { return (uint16_t)(rnd64() % P); }
static uint16_t rndnz(void)  { return (uint16_t)(1 + (rnd64() % (P - 1))); }

/* ---- パラメーター ---- */
static int N, N1, N2, NT, WF, R, W, WE;
typedef struct { int w; int *pos; uint16_t *val; } Sp;

static Sp sp_new(int w) {
    Sp s;
    s.w = w;
    s.pos = malloc(sizeof(int) * (size_t)w);
    s.val = malloc(sizeof(uint16_t) * (size_t)w);
    return s;
}
static void sp_free(Sp *s) { free(s->pos); free(s->val); }

static void sp_sample(Sp *s, int w, int range) {
    unsigned char *used = calloc((size_t)range, 1);
    for (int i = 0; i < w; i++) {
        int p;
        do p = (int)(rnd64() % (uint64_t)range); while (used[p]);
        used[p] = 1;
        s->pos[i] = p;
        s->val[i] = rndnz();
    }
    free(used);
}

static void sp_to_dense(const Sp *a, uint16_t *out) {
    memset(out, 0, sizeof(uint16_t) * (size_t)N);
    for (int i = 0; i < a->w; i++) out[a->pos[i]] = add(out[a->pos[i]], a->val[i]);
}

static void sp_mul_acc(const Sp *a, const uint16_t * restrict d, uint16_t * restrict out) {
    const int n = N;
    const int w = a->w;
    const int * restrict pos = a->pos;
    const uint16_t * restrict val = a->val;

    #pragma omp parallel for schedule(static)
    for (int j = 0; j < n; j++) {
        uint16_t acc = out[j];
        for (int t = 0; t < w; t++) {
            int i = j - pos[t];
            if (i < 0) i += n;
            uint16_t di = d[i];
            if (di) acc = add(acc, EXP[(int)LOG[di] + (int)LOG[val[t]]]);
        }
        out[j] = acc;
    }
}

/* ---- 鍵 ---- */
static uint16_t *H, *S_;
static Sp X_, Y_;
static void keygen(void) {
    H = malloc(sizeof(uint16_t) * (size_t)N);
    S_ = malloc(sizeof(uint16_t) * (size_t)N);
    for (int i = 0; i < N; i++) H[i] = rndsym();
    X_ = sp_new(W); Y_ = sp_new(W);
    sp_sample(&X_, W, N); sp_sample(&Y_, W, N);
    sp_to_dense(&X_, S_);
    sp_mul_acc(&Y_, H, S_);
}

/* ---- RS検査行列シンドローム S_j = sum_i V_i * alpha^{i*j} mod P ---- */
static void syndromes(const uint16_t * restrict V, int len, uint16_t * restrict S) {
    #pragma omp parallel for schedule(guided)
    for (int j = 1; j <= R; j++) {
        uint16_t acc = 0;
        for (int i = len - 1; i >= 0; i--) {
            uint16_t vi = V[i];
            if (acc) acc = EXP[(int)LOG[acc] + j];
            acc = add(acc, vi);
        }
        S[j - 1] = acc;
    }
}

static int cmpint(const void *a, const void *b) {
    int x = *(const int *)a, y = *(const int *)b;
    return (x > y) - (x < y);
}

/* ---- 暗号化 (m: WF記号, 各 0..P-2) ---- */
static void encrypt(const uint16_t *m, uint16_t *u, uint16_t *g) {
    uint64_t sd = 1469598103934665603ULL;
    for (int i = 0; i < WF; i++) { sd ^= m[i]; sd *= 1099511628211ULL; }
    for (int i = 0; i < 64 && i < N; i++) { sd ^= H[i]; sd *= 1099511628211ULL; }
    rs = sd;

    Sp r1 = sp_new(W), r2 = sp_new(W), e = sp_new(WE), fp = sp_new(WF);
    sp_sample(&r1, W, N);
    sp_sample(&r2, W, N);
    sp_sample(&e, WE, N);
    sp_sample(&fp, WF, N2);
    qsort(fp.pos, (size_t)WF, sizeof(int), cmpint);

    uint16_t *z = calloc((size_t)N, sizeof(uint16_t));
    sp_to_dense(&r1, u);
    sp_mul_acc(&r2, H, u);
    sp_mul_acc(&r2, S_, z);
    for (int i = 0; i < e.w; i++) z[e.pos[i]] = add(z[e.pos[i]], e.val[i]);

    syndromes(z, N1, g);

    #pragma omp parallel for schedule(static)
    for (int j = 1; j <= R; j++) {
        uint16_t acc = g[j - 1];
        for (int i = 0; i < WF; i++) {
            uint16_t val = (uint16_t)(m[i] + 1);
            int p = N1 + fp.pos[i];
            int exp_idx = (int)(((long)p * j) % NN);
            acc = add(acc, EXP[(int)LOG[val] + exp_idx]);
        }
        g[j - 1] = acc;
    }

    free(z);
    sp_free(&r1); sp_free(&r2); sp_free(&e); sp_free(&fp);
}

/* ---- シンドロームからの復号 (GF(P) 用 BM + 並列Chien + Forney) ---- */
static int syn_decode(const uint16_t * restrict S, int *loc, uint16_t *val) {
    const int T2 = R, t = R / 2;
    uint16_t *C = calloc((size_t)(T2 + 2), sizeof(uint16_t));
    uint16_t *B = calloc((size_t)(T2 + 2), sizeof(uint16_t));
    uint16_t *Tm = calloc((size_t)(T2 + 2), sizeof(uint16_t));
    C[0] = 1; B[0] = 1;
    int L = 0, mm = 1;
    uint16_t b = 1;

    for (int n = 0; n < T2; n++) {
        uint16_t d = S[n];
        int limit = (L < n) ? L : n;
        for (int i = 1; i <= limit; i++) {
            uint16_t ci = C[i], sni = S[n - i];
            if (ci && sni) d = add(d, EXP[(int)LOG[ci] + (int)LOG[sni]]);
        }
        if (!d) { mm++; continue; }
        int lcoef = LOG[mul(d, inv(b))];
        if (2 * L <= n) {
            memcpy(Tm, C, sizeof(uint16_t) * (size_t)(L + 1));
            for (int i = 0; i + mm <= T2 + 1; i++) {
                uint16_t bi = B[i];
                if (bi) C[i + mm] = sub(C[i + mm], EXP[(int)LOG[bi] + lcoef]);
            }
            L = n + 1 - L;
            memcpy(B, Tm, sizeof(uint16_t) * (size_t)(L + 1));
            b = d;
            mm = 1;
        } else {
            for (int i = 0; i + mm <= T2 + 1; i++) {
                uint16_t bi = B[i];
                if (bi) C[i + mm] = sub(C[i + mm], EXP[(int)LOG[bi] + lcoef]);
            }
            mm++;
        }
    }

    int ret = -1;
    if (L <= 0 || L > t) goto done;

    int nnz = 0;
    int *nz = malloc(sizeof(int) * (size_t)(L + 1));
    int *l0 = malloc(sizeof(int) * (size_t)(L + 1));
    for (int j = 0; j <= L; j++) {
        if (C[j]) { nz[nnz] = j; l0[nnz] = LOG[C[j]]; nnz++; }
    }

    int nloc = 0, bad = 0;
    int nthreads = omp_get_max_threads();
    int chunk = (NN + nthreads - 1) / nthreads;

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        int start = tid * chunk;
        int end = start + chunk;
        if (end > NN) end = NN;

        int *lt = malloc(sizeof(int) * (size_t)(nnz ? nnz : 1));
        int *tloc = malloc(sizeof(int) * (size_t)(L + 1));
        int tcnt = 0, tbad = 0;

        for (int q = 0; q < nnz; q++) {
            long e = (long)l0[q] - (long)nz[q] * start;
            e %= NN;
            if (e < 0) e += NN;
            lt[q] = (int)e;
        }

        for (int i = start; i < end; i++) {
            uint16_t sum = 0;
            for (int q = 0; q < nnz; q++) {
                int x = lt[q];
                sum = add(sum, EXP[x]);
                x -= nz[q];
                if (x < 0) x += NN;
                lt[q] = x;
            }
            if (!sum) {
                if (i >= NT || tcnt >= L) { tbad = 1; break; }
                tloc[tcnt++] = i;
            }
        }
        free(lt);

        #pragma omp critical
        {
            if (tbad) bad = 1;
            else if (!bad) {
                if (nloc + tcnt > L) bad = 1;
                else {
                    memcpy(loc + nloc, tloc, sizeof(int) * (size_t)tcnt);
                    nloc += tcnt;
                }
            }
        }
        free(tloc);
    }

    free(nz); free(l0);
    if (bad || nloc != L) goto done;
    qsort(loc, (size_t)nloc, sizeof(int), cmpint);

    /* 誤り評価多項式 Omega(x) = S(x) * C(x) mod x^L */
    uint16_t *Om = calloc((size_t)(L + 1), sizeof(uint16_t));
    for (int k = 0; k < L; k++) {
        uint16_t a = 0;
        for (int j = 0; j <= k; j++) {
            uint16_t cj = C[j], sk = S[k - j];
            if (cj && sk) a = add(a, EXP[(int)LOG[cj] + (int)LOG[sk]]);
        }
        Om[k] = a;
    }

    /* 素体 GF(P) の Forney の公式: e_i = - Omega(alpha^{-i}) / C'(alpha^{-i}) */
    int den_zero = 0;
    for (int q = 0; q < L; q++) {
        int i = loc[q];
        uint16_t xi = EXP[(NN - (i % NN)) % NN];
        uint16_t num = 0;
        for (int k = L - 1; k >= 0; k--) num = add(mul(num, xi), Om[k]);

        /* 正式な微分 C'(x) = sum_{j=1}^L j * C[j] * x^{j-1} */
        uint16_t den = 0;
        for (int j = L; j >= 1; j--) {
            uint16_t term = mul((uint16_t)(j % P), C[j]);
            den = add(mul(den, xi), term);
        }
        if (!den) { den_zero = 1; break; }
        val[q] = neg(mul(num, inv(den)));
    }
    free(Om);
    if (!den_zero) ret = L;

done:
    free(C); free(B); free(Tm);
    return ret;
}

/* ---- 復号 + FO風再暗号化検証 ---- */
static int decrypt(const uint16_t *u, const uint16_t *g, uint16_t *m,
                   int *nerr, int *ntail, int *u_eq_out, int *g_eq_out) {
    *u_eq_out = 0;
    *g_eq_out = 0;

    uint16_t *uy = calloc((size_t)N, sizeof(uint16_t));
    sp_mul_acc(&Y_, u, uy);

    uint16_t *S = malloc(sizeof(uint16_t) * (size_t)R);
    uint16_t *Sy = malloc(sizeof(uint16_t) * (size_t)R);
    syndromes(uy, N1, Sy);
    for (int j = 0; j < R; j++) S[j] = sub(g[j], Sy[j]);
    free(uy); free(Sy);

    int *loc = malloc(sizeof(int) * (size_t)(R / 2 + 2));
    uint16_t *val = malloc(sizeof(uint16_t) * (size_t)(R / 2 + 2));
    int L = syn_decode(S, loc, val);
    free(S);
    *nerr = L;
    if (L < 0) { free(loc); free(val); return 0; }

    int cnt = 0;
    int *tp = malloc(sizeof(int) * (size_t)(L + 1));
    uint16_t *tv = malloc(sizeof(uint16_t) * (size_t)(L + 1));
    for (int q = 0; q < L; q++) {
        if (loc[q] >= N1) { tp[cnt] = loc[q]; tv[cnt] = val[q]; cnt++; }
    }
    *ntail = cnt;

    int ok = (cnt == WF);
    if (ok) {
        for (int a = 0; a < cnt; a++) {
            for (int b = a + 1; b < cnt; b++) {
                if (tp[b] < tp[a]) {
                    int p = tp[a]; tp[a] = tp[b]; tp[b] = p;
                    uint16_t v = tv[a]; tv[a] = tv[b]; tv[b] = v;
                }
            }
        }
        for (int i = 0; i < WF; i++) {
            if (tv[i] == 0) { ok = 0; break; }
            m[i] = (uint16_t)(tv[i] - 1);
        }
    }
    free(loc); free(val); free(tp); free(tv);
    if (!ok) return 0;

    uint16_t *u2 = malloc(sizeof(uint16_t) * (size_t)N);
    uint16_t *g2 = malloc(sizeof(uint16_t) * (size_t)R);
    encrypt(m, u2, g2);
    int u_eq = !memcmp(u, u2, sizeof(uint16_t) * (size_t)N);
    int g_eq = !memcmp(g, g2, sizeof(uint16_t) * (size_t)R);
    free(u2); free(g2);

    *u_eq_out = u_eq;
    *g_eq_out = g_eq;
    return u_eq && g_eq;
}

static long pw(long a, long e, long m) {
    long r = 1; a %= m;
    while (e) { if (e & 1) r = r * a % m; a = a * a % m; e >>= 1; }
    return r;
}
static int is_prime(long n) {
    if (n < 2) return 0;
    for (long d = 2; d * d <= n; d++) if (n % d == 0) return 0;
    return 1;
}
static int good_N(long n) {
    if (!is_prime(n)) return 0;
    long m = n - 1, f = m;
    for (long p = 2; p * p <= f; p++) if (f % p == 0) {
        if (pw(P, m / p, n) == 1) return 0;
        while (f % p == 0) f /= p;
    }
    if (f > 1 && pw(P, m / f, n) == 1) return 0;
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
    double rho = 1.0 - __builtin_exp(-lam);
    printf("q=%d (prime field) n=%d (N1=%d noise | N2=%d msg) R=%d t=%d  N=%d w=w_r=%d w_e=%d WF=%d threads=%d\n",
           P, NT, N1, N2, R, R / 2, N, W, WE, WF, omp_get_max_threads());
    printf("lambda=%.3f rho=%.3f expected noise weight in N1: %.0f  (+WF=%d) vs t=%d\n",
           lam, rho, rho * N1, WF, R / 2);
    fflush(stdout);

    rs = 12345; keygen();
    uint16_t *m = malloc(sizeof(uint16_t) * (size_t)WF);
    uint16_t *m2 = malloc(sizeof(uint16_t) * (size_t)WF);
    uint16_t *u = malloc(sizeof(uint16_t) * (size_t)N);
    uint16_t *g = malloc(sizeof(uint16_t) * (size_t)R);

    int okc = 0;
    for (int tr = 0; tr < trials; tr++) {
        for (int i = 0; i < WF; i++) m[i] = (tr == 0) ? 0 : (uint16_t)(rnd64() % (P - 1));
        double t0 = now_sec();
        encrypt(m, u, g);
        double te = now_sec() - t0;

        t0 = now_sec();
        int nerr = -1, ntail = -1, u_eq = 0, g_eq = 0;
        memset(m2, 0, sizeof(uint16_t) * (size_t)WF);
        int ok = decrypt(u, g, m2, &nerr, &ntail, &u_eq, &g_eq);
        double td = now_sec() - t0;

        int match_cnt = 0;
        int first_diff = -1;
        for (int i = 0; i < WF; i++) {
            if (m[i] == m2[i]) {
                match_cnt++;
            } else if (first_diff < 0) {
                first_diff = i;
            }
        }

        int exact_ok = ok && (match_cnt == WF);
        okc += exact_ok;

        printf("trial %d%s: %s  match=%d/%d  u_eq=%d g_eq=%d  errors=%d tail=%d  enc %.2fs dec %.2fs",
               tr, tr == 0 ? "(m=0)" : "",
               exact_ok ? "VERIFIED_OK" : "VERIFY_FAIL",
               match_cnt, WF, u_eq, g_eq, nerr, ntail, te, td);
        if (first_diff >= 0) {
            printf("  (first_diff@%d: orig=%u dec=%u)",
                   first_diff, (unsigned)m[first_diff], (unsigned)m2[first_diff]);
        }
        int show = WF < 4 ? WF : 4;
        printf("  m[0..%d]=", show - 1);
        for (int i = 0; i < show; i++) printf("%u%s", (unsigned)m[i], i + 1 < show ? "," : "");
        printf(" -> m2=");
        for (int i = 0; i < show; i++) printf("%u%s", (unsigned)m2[i], i + 1 < show ? "," : "");
        printf("\n");
        fflush(stdout);
    }
    printf("success %d/%d   ciphertext: u=%d + g=%d symbols\n", okc, trials, N, R);
    return 0;
}
