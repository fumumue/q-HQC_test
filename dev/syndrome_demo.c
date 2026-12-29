/*
 * syndrome_demo.c -- 手順が見える最小のデモ:  g = f - H(u*y)  から m を取り出す
 *
 *   体 F_p (p = 20023)、環 R = F_p[X]/(X^n - 1)、n = 20011
 *
 *   鍵      h: 乱数(公開)   x, y: 疎ベクトル(秘密、重み w)   s = x + h*y (公開)
 *   暗号化  r1, r2, m: 疎ベクトル(重み w)
 *             u = r1 + h*r2          (密なベクトル。そのまま送る)
 *             v = s*r2 + m           (密なベクトル。送らずに f = H*v だけ送る)
 *             f = H*v                (シンドローム。2t 個の値)
 *   復号    z = u*y
 *             g = f - H*z  = H*(v - u*y) = H*N,   N = x*r2 - y*r1 + m   (重みは約 30% に収まるよう w を選ぶ)
 *           1. g から RS のシンドローム復号で N を復元する (N の非零数が t 以下のとき成功)
 *           2. N と秘密鍵 (x, y) から、多数決で r2 と r1 を求める
 *           3. 残り  m = N - x*r2 + y*r1  が平文
 *
 *   H は RS 符号の検査行列:  (H v)_i = sum_j v_j * (j+1)^i   (i = 0 .. 2t-1)
 *
 *   注意: 実験用です。乱数は暗号用ではなく、FO変換もありません。
 *
 * build:  cc -O2 -o syndrome_demo syndrome_demo.c -lm
 * usage:  ./syndrome_demo [-w 重み] [-t 訂正数t] [-u 多数決の閾値] [-T 試行回数] [-s 乱数の種] [-n N -p P]
 *         既定: n=20011 p=20023 w=60 (ノイズ密度 約30%)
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

/* ---------------- 乱数 ---------------- */
static u64 rs_ = 88172645463325252ULL;
static u64 rnd(void) { rs_ ^= rs_ >> 12; rs_ ^= rs_ << 25; rs_ ^= rs_ >> 27; return rs_ * 2685821657736338717ULL; }
static u32 rnd_mod(u32 m) { return (u32)(rnd() % m); }

/* ---------------- F_p の計算 ---------------- */
static inline u32 mulm(u32 a, u32 b) { return (u32)((u64)a * b % P); }
static inline u32 addm(u32 a, u32 b) { u32 c = a + b; return c >= P ? c - P : c; }
static inline u32 subm(u32 a, u32 b) { return a >= b ? a - b : a + P - b; }
static u32 powm(u32 a, u64 e) { u32 r = 1; while (e) { if (e & 1) r = mulm(r, a); a = mulm(a, a); e >>= 1; } return r; }
static u32 invm(u32 a) { return powm(a, P - 2); }
static int is_prime(u32 x) { if (x < 2) return 0; for (u32 d = 2; (u64)d * d <= x; d++) if (x % d == 0) return 0; return 1; }

/* ---------------- 疎ベクトル ---------------- */
typedef struct { int w; int *pos; u32 *val; } sparse_t;

static sparse_t sp_new(int w) {                       /* 重み w、位置は相異なる乱数、値は 1..p-1 の乱数 */
    sparse_t s; s.w = w; s.pos = malloc(sizeof(int) * (w ? w : 1)); s.val = malloc(sizeof(u32) * (w ? w : 1));
    char *used = calloc(N, 1);
    for (int i = 0; i < w; i++) { int q; do q = (int)rnd_mod(N); while (used[q]); used[q] = 1; s.pos[i] = q; s.val[i] = 1 + rnd_mod(P - 1); }
    free(used);
    return s;
}
static void sp_free(sparse_t *s) { free(s->pos); free(s->val); }

/* out = a * d  (a: 疎, d: 密, 巡回畳み込み mod X^n - 1) */
static void mul_sparse_dense(u32 *out, const sparse_t *a, const u32 *d) {
    u64 *acc = calloc(N, sizeof(u64));
    for (int t = 0; t < a->w; t++) {
        u32 sh = (u32)a->pos[t]; u64 c = a->val[t];
        for (u32 i = 0; i < N; i++) { u32 k = i + sh; if (k >= N) k -= N; acc[k] += c * d[i]; }
    }
    for (u32 i = 0; i < N; i++) out[i] = (u32)(acc[i] % P);
    free(acc);
}
static int weight(const u32 *a) { int c = 0; for (u32 i = 0; i < N; i++) c += a[i] != 0; return c; }

/* ---------------- シンドローム H ---------------- */
/* S_i = sum_j vec_j * (j+1)^i , i = 0 .. ns-1 */
static void synd(const u32 *vec, int ns, u32 *S) {
    u32 *pw = malloc(sizeof(u32) * N);
    for (u32 j = 0; j < N; j++) pw[j] = 1;
    for (int i = 0; i < ns; i++) {
        u64 acc = 0;
        for (u32 j = 0; j < N; j++) { acc += (u64)vec[j] * pw[j]; pw[j] = (u32)((u64)pw[j] * (j + 1) % P); }
        S[i] = (u32)(acc % P);
    }
    free(pw);
}

/* ---------------- RS のシンドローム復号 (Berlekamp-Massey + Chien + Forney) ---------------- */
static int bm(const u32 *S, int ns, u32 *C) {            /* 誤り位置多項式 C を求める。戻り値は次数 L */
    int cap = ns + 2;
    u32 *B = calloc(cap, sizeof(u32)), *T = calloc(cap, sizeof(u32));
    memset(C, 0, cap * sizeof(u32));
    C[0] = 1; B[0] = 1;
    int L = 0, lb = 0, m = 1; u32 b = 1;
    for (int i = 0; i < ns; i++) {
        u64 d = S[i];
        for (int j = 1; j <= L; j++) d += (u64)C[j] * S[i - j];
        u32 dd = (u32)(d % P);
        if (dd == 0) { m++; continue; }
        u32 coef = mulm(dd, invm(b));
        int change = (2 * L <= i);
        if (change) memcpy(T, C, (L + 1) * sizeof(u32));
        for (int j = 0; j <= lb && j + m < cap; j++) C[j + m] = subm(C[j + m], mulm(coef, B[j]));
        if (change) { int Ln = i + 1 - L; memset(B, 0, cap * sizeof(u32)); memcpy(B, T, (L + 1) * sizeof(u32)); lb = L; L = Ln; b = dd; m = 1; }
        else m++;
    }
    free(B); free(T);
    return L;
}

/* g (2t 個) から、重み <= t のベクトル Nout を復元する。成功なら重み、失敗なら -1 */
static int rs_synd_decode(const u32 *S, int ns, u32 *Nout) {
    memset(Nout, 0, sizeof(u32) * N);
    int allz = 1;
    for (int i = 0; i < ns; i++) if (S[i]) { allz = 0; break; }
    if (allz) return 0;
    u32 *Lam = malloc(sizeof(u32) * (ns + 2));
    int L = bm(S, ns, Lam);
    if (L > ns / 2) { free(Lam); return -1; }                   /* 誤りが多すぎる */
    int *roots = malloc(sizeof(int) * (L + 1)), nr = 0;
    for (u32 j = 0; j < N && nr <= L; j++) {                    /* Chien 探索: 位置 j は (j+1)^-1 が根 */
        u32 xi = invm(j + 1), acc = 0;
        for (int l = L; l >= 0; l--) acc = addm(mulm(acc, xi), Lam[l]);
        if (acc == 0) roots[nr++] = (int)j;
    }
    if (nr != L) { free(Lam); free(roots); return -1; }
    u32 *Om = calloc(L + 1, sizeof(u32));
    for (int i = 0; i < L; i++) { u64 a = 0; for (int l = 0; l <= i; l++) a += (u64)Lam[l] * S[i - l]; Om[i] = (u32)(a % P); }
    for (int q = 0; q < nr; q++) {                              /* Forney の公式で値を求める */
        u32 X = (u32)roots[q] + 1, xi = invm(X), num = 0, den = 0;
        for (int i = L - 1; i >= 0; i--) num = addm(mulm(num, xi), Om[i]);
        for (int i = L; i >= 1; i--) den = addm(mulm(den, xi), mulm((u32)i % P, Lam[i]));
        if (den == 0) { free(Lam); free(roots); free(Om); return -1; }
        Nout[roots[q]] = subm(0, mulm(mulm(X, num), invm(den)));
    }
    free(Lam); free(roots); free(Om);
    return nr;
}

/* ---------------- 多数決復号 ----------------
 * N[j+a] = x_a * r2_j + (他の項)  なので、比 N[j+a]/x_a を x の台 a ごとに集めて最頻値を見る。
 * r2_j != 0 の位置では多くの a で比が r2_j に揃い、r2_j = 0 の位置では揃わない。 */
static u32 *vcnt = NULL, *vstamp = NULL, vstampc = 0;
static void vote_pass(const u32 *R, const sparse_t *S, int sign, u32 *bval, int *bcnt) {
    int w = S->w;
    u32 *iv = malloc(sizeof(u32) * (w ? w : 1));
    for (int a = 0; a < w; a++) { u32 v = invm(S->val[a]); iv[a] = sign < 0 ? subm(0, v) : v; }
    if (!vcnt) { vcnt = calloc(P, sizeof(u32)); vstamp = calloc(P, sizeof(u32)); }
    for (u32 j = 0; j < N; j++) {
        int best = 0; u32 bv = 0;
        vstampc++;
        for (int a = 0; a < w; a++) {
            u32 idx = j + S->pos[a]; if (idx >= N) idx -= N;
            u32 r = R[idx]; if (!r) continue;
            u32 v = mulm(r, iv[a]);
            if (vstamp[v] != vstampc) { vstamp[v] = vstampc; vcnt[v] = 0; }
            int c = (int)++vcnt[v];
            if (c > best) { best = c; bv = v; }
        }
        bval[j] = bv; bcnt[j] = best;
    }
    free(iv);
}
/* 票が tau 以上の位置を採用し、見つけた項を N から引いて繰り返す(ピーリング)。戻り値は反復回数 */
static int vote_decode(const u32 *Nv, const sparse_t *x, const sparse_t *y, int tau, int iters, u32 *r2h, u32 *r1h) {
    u32 *R = malloc(sizeof(u32) * N), *bx = malloc(sizeof(u32) * N), *by = malloc(sizeof(u32) * N);
    int *cx = malloc(sizeof(int) * N), *cy = malloc(sizeof(int) * N), *ml = malloc(sizeof(int) * N), *rl = malloc(sizeof(int) * N);
    int nm = 0, nr = 0, it;
    memcpy(R, Nv, sizeof(u32) * N);
    memset(r2h, 0, sizeof(u32) * N); memset(r1h, 0, sizeof(u32) * N);
    for (it = 0; it < iters; it++) {
        vote_pass(R, x, +1, bx, cx);                 /* N = x*r2 - y*r1 + m  なので r2 は x で、r1 は -y で割る */
        vote_pass(R, y, -1, by, cy);
        int nf = 0;
        for (u32 j = 0; j < N; j++) {
            if (!r2h[j] && cx[j] >= tau) { r2h[j] = bx[j]; ml[nm++] = (int)j; nf++; }
            if (!r1h[j] && cy[j] >= tau) { r1h[j] = by[j]; rl[nr++] = (int)j; nf++; }
        }
        if (!nf) break;
        u64 *acc = malloc(sizeof(u64) * N);
        for (u32 i = 0; i < N; i++) acc[i] = Nv[i];
        for (int q = 0; q < nm; q++) for (int a = 0; a < x->w; a++) acc[(u32)(x->pos[a] + ml[q]) % N] += (u64)(P - x->val[a]) * r2h[ml[q]];
        for (int q = 0; q < nr; q++) for (int b = 0; b < y->w; b++) acc[(u32)(y->pos[b] + rl[q]) % N] += (u64)y->val[b] * r1h[rl[q]];
        for (u32 i = 0; i < N; i++) R[i] = (u32)(acc[i] % P);
        free(acc);
    }
    free(R); free(bx); free(by); free(cx); free(cy); free(ml); free(rl);
    return it;
}

/* ---------------- main ---------------- */
int main(int argc, char **argv) {
    int w = 600, T = 1, tt = -1, tau = -1; u64 seed = 1;
    for (int i = 1; i + 1 < argc; i += 2) {
        const char *o = argv[i]; long v = atol(argv[i + 1]);
        if (!strcmp(o, "-w")) w = (int)v; else if (!strcmp(o, "-t")) tt = (int)v; else if (!strcmp(o, "-u")) tau = (int)v;
        else if (!strcmp(o, "-T")) T = (int)v; else if (!strcmp(o, "-s")) seed = (u64)v;
        else if (!strcmp(o, "-n")) N = (u32)v; else if (!strcmp(o, "-p")) P = (u32)v;
        else { fprintf(stderr, "unknown option %s\n", o); return 1; }
    }
    if (!is_prime(N) || !is_prime(P) || P <= N) { fprintf(stderr, "n と p は素数で p > n が必要です\n"); return 1; }
    rs_ ^= seed * 0x9E3779B97F4A7C15ULL; for (int i = 0; i < 8; i++) rnd();

    /* ノイズ N = x*r2 - y*r1 + m の重みの見積もり: 各項が重ならなければ 3w 個ではなく w*w*2 + w 個。重なりを考えると n(1 - e^-lambda) 個 */
    double lam = (2.0 * w * w + w) / N, q = exp(-lam);
    double mean = N * (1 - q), sd = sqrt(N * q * (1 - (1 + lam) * q));
    int t = tt > 0 ? tt : (int)(mean + 13 * sd) + 1;              /* 訂正数 t: 典型の重み + 13 標準偏差 */
    int ns = 2 * t;
    if (tau < 0) tau = w >= 30 ? 15 : (w / 2 > 3 ? w / 2 : 3);
    printf("n=%u p=%u  w=%d  ノイズ N の重み: 平均 %.0f (%.1f%%) 標準偏差 %.1f\n", N, P, w, mean, 100 * mean / N, sd);
    printf("RS: 訂正数 t=%d, 送るシンドローム f は %d 個 (v は %u 個)。多数決の閾値 tau=%d\n\n", t, ns, N, tau);

    u32 *h = malloc(sizeof(u32) * N), *s = malloc(sizeof(u32) * N), *u = malloc(sizeof(u32) * N), *v = malloc(sizeof(u32) * N);
    u32 *z = malloc(sizeof(u32) * N), *Nt = malloc(sizeof(u32) * N), *Nh = malloc(sizeof(u32) * N);
    u32 *f = malloc(sizeof(u32) * ns), *Sz = malloc(sizeof(u32) * ns), *g = malloc(sizeof(u32) * ns);
    u32 *r2h = malloc(sizeof(u32) * N), *r1h = malloc(sizeof(u32) * N), *mh = malloc(sizeof(u32) * N), *md = malloc(sizeof(u32) * N);
    int okc = 0;

    for (int tr = 0; tr < T; tr++) {
        printf("=== 試行 %d ===\n", tr);
        /* 鍵生成 */
        for (u32 i = 0; i < N; i++) h[i] = rnd_mod(P);
        sparse_t x = sp_new(w), y = sp_new(w);
        mul_sparse_dense(s, &y, h);
        for (int i = 0; i < w; i++) s[x.pos[i]] = addm(s[x.pos[i]], x.val[i]);                   /* s = x + h*y */
        /* 暗号化 */
        sparse_t r1 = sp_new(w), r2 = sp_new(w), m = sp_new(w);
        mul_sparse_dense(u, &r2, h);
        for (int i = 0; i < w; i++) u[r1.pos[i]] = addm(u[r1.pos[i]], r1.val[i]);                /* u = r1 + h*r2 */
        mul_sparse_dense(v, &r2, s);
        for (int i = 0; i < w; i++) v[m.pos[i]] = addm(v[m.pos[i]], m.val[i]);                   /* v = s*r2 + m */
        clock_t c0 = clock();
        synd(v, ns, f);                                                                           /* f = H*v */
        printf("[暗号化] u の重み %d (%.0f%%), v の重み %d (%.0f%%)  <- u, v 自体は密。f = H*v は %d 個だけ送る (%.2fs)\n",
               weight(u), 100.0 * weight(u) / N, weight(v), 100.0 * weight(v) / N, ns, (double)(clock() - c0) / CLOCKS_PER_SEC);

        /* 復号 */
        mul_sparse_dense(z, &y, u);                                                               /* z = u*y */
        for (u32 i = 0; i < N; i++) Nt[i] = subm(v[i], z[i]);                                     /* 正解の N (確認用) */
        c0 = clock();
        synd(z, ns, Sz);                                                                          /* H*(u*y) */
        for (int i = 0; i < ns; i++) g[i] = subm(f[i], Sz[i]);                                    /* g = f - H*(u*y) = H*N */
        printf("[復号 1] g = f - H(u*y) を計算。 真の N の重み = %d (%.1f%%), t = %d\n", weight(Nt), 100.0 * weight(Nt) / N, t);
        int dw = rs_synd_decode(g, ns, Nh);
        int n_ok = dw >= 0 && !memcmp(Nh, Nt, sizeof(u32) * N);
        printf("[復号 2] g から RS のシンドローム復号で N を復元: %s (重み %d, %.2fs)\n", n_ok ? "成功" : "失敗", dw, (double)(clock() - c0) / CLOCKS_PER_SEC);
        int ok = 0;
        if (n_ok) {
            c0 = clock();
            int its = vote_decode(Nh, &x, &y, tau, 12, r2h, r1h);                                 /* r2, r1 を多数決で求める */
            int c2 = 0, c1 = 0;
            u32 *r2d = calloc(N, sizeof(u32)), *r1d = calloc(N, sizeof(u32));
            for (int i = 0; i < w; i++) { r2d[r2.pos[i]] = r2.val[i]; r1d[r1.pos[i]] = r1.val[i]; }
            for (u32 i = 0; i < N; i++) { c2 += r2h[i] == r2d[i]; c1 += r1h[i] == r1d[i]; }
            printf("[復号 3] 多数決 (%d 回): r2 %s, r1 %s (%.2fs)\n", its, c2 == (int)N ? "復元" : "不一致", c1 == (int)N ? "復元" : "不一致", (double)(clock() - c0) / CLOCKS_PER_SEC);
            free(r2d); free(r1d);
            u64 *acc = malloc(sizeof(u64) * N);                                                   /* m = N - x*r2 + y*r1 */
            for (u32 i = 0; i < N; i++) acc[i] = Nh[i];
            for (u32 j = 0; j < N; j++) {
                if (r2h[j]) for (int a = 0; a < x.w; a++) acc[(u32)(x.pos[a] + j) % N] += (u64)(P - x.val[a]) * r2h[j];
                if (r1h[j]) for (int b = 0; b < y.w; b++) acc[(u32)(y.pos[b] + j) % N] += (u64)y.val[b] * r1h[j];
            }
            for (u32 i = 0; i < N; i++) mh[i] = (u32)(acc[i] % P);
            free(acc);
            memset(md, 0, sizeof(u32) * N);
            for (int i = 0; i < w; i++) md[m.pos[i]] = m.val[i];
            ok = !memcmp(mh, md, sizeof(u32) * N);
            printf("[復号 4] 残り N - x*r2 + y*r1 = m (重み %d): 元の m と %s\n", weight(mh), ok ? "一致" : "不一致");
        }
        printf("=> %s\n\n", ok ? "m を復元できました" : "失敗");
        okc += ok;
        sp_free(&x); sp_free(&y); sp_free(&r1); sp_free(&r2); sp_free(&m);
    }
    printf("成功 %d / %d\n", okc, T);
    return 0;
}
