/* -*- mode: C; coding:utf-8 -*-
 *
 * fujiyama_pke4.c : HQC 型 + シンドローム暗号文 の PKE (環を X^NH - 1 に縮めた版)
 *
 *   global-p.h / struct.h / chash-p.c と一緒にコンパイルする:
 *       gcc -O2 -o fujiyama_pke4 fujiyama_pke4.c
 *
 *  環   : R = F_N[X]/(X^NH - 1)   (NH < N, 巡回畳み込み, 係数は mod N)
 *         h, s, u, x, y, r1, r2, e はすべて位置 0..NH-1 だけを使う。
 *  符号 : F_N 全点 a_j=j (長さ N) 上の Goppa(=GRS) 符号, Goppa多項式 g (次数 K) は【公開】
 *         H v := S(x) = sum_j v_j/(x-a_j) mod g(x)   の K 個の係数 (検査行列は作らない)
 *
 *  鍵生成 : 秘密鍵 y (疎), x (疎)       公開鍵 (g, h, s = x + h*y)
 *  暗号化 : r1, r2, e (疎) を選ぶ
 *             u  = r1 + h*r2
 *             v  = s*r2 + e + m              (m は位置 NH..N-1 に平文を直接置く)
 *             s1 = H v                       (K 個)
 *           暗号文 c = (s1, u)               ※ v そのものは送らない
 *  復号   : s1 - H(u*y) = H( v - u*y ) = H( x*r2 - r1*y + e + m )
 *           これを Goppa 符号で復号して誤りを得る。誤りのうち
 *             位置 0..NH-1     = x*r2 - r1*y + e   (雑音)
 *             位置 NH..N-1     = m                  (平文)
 *           は台が重ならないので、m は多数決や誤り訂正なしで読み出せる。
 *           誤り重み <= NCAP なら Goppa 符号 (MDS) の復号が必ず成功する。
 *
 *  位置0の扱い: 通常の誤り位置多項式は a=0 を表せない。T_0 だけが位置0を見るので、
 *    T_1..T_{K-1} (K-1 個) で位置 1..N-1 を復号し、位置0の値は T_0 から求める。
 *    このため訂正限界は NCAP = (K-1)/2 (T=K/2 より 1 小さい)。
 *
 *  使い方:
 *    ./fujiyama_pke4 [平文]                 暗号化→復号のデモ
 *    ./fujiyama_pke4 --verify [回数]        式・重み・復号の検証 (既定 100 回)
 *    ./fujiyama_pke4 --dfr [回数]           復号失敗の有無を調べる (既定 1000000 回)
 *    オプション: -m 平文バイト数  -nh 環の次数  -wx -wy -wr1 -wr2 -we (疎多項式の重み)
 *    N, K, T は global-p.h / struct.h 側で設定し、コマンドラインでは変更しない。
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <assert.h>

#include "global-p.h"
#include "struct.h"
#include "chash-p.c"

#define NCAP ((K - 1) / 2) /* 位置0を除いた K-1 個のシンドロームで訂正できる最大重み */
#define SPMAX 256
#define PT_MAX 190

typedef struct
{
    int n;
    int pos[SPMAX];
    int val[SPMAX];
} hq_sp; /* 疎多項式: n 個の (位置, 値) */

typedef struct
{
    int wx, wy, wr1, wr2, we; /* 疎多項式の重み */
    int pt_len;               /* 平文バイト数 (位置 NH.. に置く) */
    int nh;                   /* 環 X^NH - 1 の次数 (NH < N) */
} hq_par;

static hq_par par = {6, 6, 5, 5, 6, 64, 563};

typedef struct
{
    unsigned short g[K + 1]; /* Goppa 多項式 (公開) */
    unsigned short h[N];     /* 公開 h */
    unsigned short s[N];     /* 公開 s = x + h*y */
} hq_pk;

typedef struct
{
    hq_sp y; /* 秘密鍵 */
    hq_sp x; /* 検証用に保持 (復号には不要) */
} hq_sk;

typedef struct
{
    unsigned short s1[K]; /* s1 = H v */
    unsigned short u[N];  /* u = r1 + h*r2 */
} hq_ct;

typedef struct
{ /* 検証用の内部値 */
    hq_sp r1, r2, e;
    unsigned short m[N];
    unsigned short v[N];
} hq_dbg;

/* ------------------------------------------------------------------ */
/* 乱数                                                                */
/* ------------------------------------------------------------------ */
static unsigned int rnd32(void)
{
    static FILE *fp = NULL;
    unsigned int v;
    if (!fp)
        fp = fopen("/dev/urandom", "rb");
    if (!fp || fread(&v, sizeof v, 1, fp) != 1)
        v = ((unsigned int)rand() << 16) ^ (unsigned int)rand();
    return v;
}
static int rnd_range(int n) { return (int)(rnd32() % (unsigned int)n); }

/* ------------------------------------------------------------------ */
/* F_N の演算                                                          */
/* ------------------------------------------------------------------ */
static int hq_pow(int a, int ex)
{
    long long r = 1, b = a % N;
    while (ex > 0)
    {
        if (ex & 1)
            r = r * b % N;
        b = b * b % N;
        ex >>= 1;
    }
    return (int)r;
}
static int hq_inv(int a) { return hq_pow(a, N - 2); }

static int invtab[N];
static unsigned short gpoly[K + 1]; /* 公開 Goppa 多項式 */
static int gval[N];                 /* g(a_j) */
static int winv[N];                 /* 1/g(a_j) */

static int hq_geval(int a)
{
    long long acc = 0;
    for (int i = K; i >= 0; i--)
        acc = (acc * a + gpoly[i]) % N;
    return (int)acc;
}

/* gpoly から表を作る。F_N に根があれば 0 を返す */
static int hq_tables(void)
{
    for (int a = 0; a < N; a++)
    {
        gval[a] = hq_geval(a);
        if (gval[a] == 0)
            return 0;
    }
    for (int a = 0; a < N; a++)
        winv[a] = hq_inv(gval[a]);
    invtab[0] = 0;
    for (int a = 1; a < N; a++)
        invtab[a] = hq_inv(a);
    return 1;
}

static void hq_goppa_gen(void)
{
    for (;;)
    {
        for (int i = 0; i < K; i++)
            gpoly[i] = (unsigned short)rnd_range(N);
        gpoly[K] = 1;
        if (hq_tables())
            break;
    }
}

/* ------------------------------------------------------------------ */
/* 疎多項式と巡回畳み込み                                              */
/* ------------------------------------------------------------------ */
static void hq_sp_random(hq_sp *s, int w)
{
    char used[N];
    memset(used, 0, sizeof used);
    s->n = 0;
    while (s->n < w)
    {
        int ps = rnd_range(par.nh);
        if (used[ps])
            continue;
        used[ps] = 1;
        s->pos[s->n] = ps;
        s->val[s->n] = 1 + rnd_range(N - 1);
        s->n++;
    }
}

static void hq_sp_dense(const hq_sp *s, unsigned short *d)
{
    memset(d, 0, N * sizeof *d);
    for (int t = 0; t < s->n; t++)
        d[s->pos[t]] = (unsigned short)s->val[t];
}

/* out = a * b  (mod X^NH - 1, 係数 mod N),  a: 密(位置0..NH-1), b: 疎 */
static void hq_mul(const unsigned short *a, const hq_sp *b, unsigned short *out)
{
    long long acc[N];
    memset(acc, 0, sizeof acc);
    for (int t = 0; t < b->n; t++)
    {
        for (int k = 0; k < par.nh; k++)
        {
            int idx = k - b->pos[t];
            if (idx < 0)
                idx += par.nh;
            acc[k] += (long long)b->val[t] * a[idx];
        }
    }
    memset(out, 0, N * sizeof *out);
    for (int k = 0; k < par.nh; k++)
        out[k] = (unsigned short)(acc[k] % N);
}

static void hq_add(const unsigned short *a, const unsigned short *b, unsigned short *out)
{
    for (int i = 0; i < N; i++)
        out[i] = (unsigned short)((a[i] + b[i]) % N);
}
static void hq_sub(const unsigned short *a, const unsigned short *b, unsigned short *out)
{
    for (int i = 0; i < N; i++)
        out[i] = (unsigned short)((a[i] + N - b[i]) % N);
}
static int hq_weight(const unsigned short *a)
{
    int w = 0;
    for (int i = 0; i < N; i++)
        if (a[i])
            w++;
    return w;
}

/* 指定区間 [begin, begin+len) の非零要素数 */
static int hq_weight_range(const unsigned short *a, int begin, int len)
{
    int w = 0;
    for (int i = begin; i < begin + len; i++)
        if (a[i] != 0)
            w++;
    return w;
}

/* ------------------------------------------------------------------ */
/* シンドローム H v  (定義式 S(x) = sum v_j/(x-a_j) mod g, 係数 K 個)  */
/* ------------------------------------------------------------------ */
static void hq_synd(const unsigned short *v, unsigned short *S)
{
    memset(S, 0, K * sizeof *S);
    for (int j = 0; j < N; j++)
    {
        if (!v[j])
            continue;
        long long c = (long long)v[j] * winv[j] % N;
        long long k = (N - c) % N, q = gpoly[K];
        for (int i = K - 1; i >= 0; i--)
        {
            S[i] = (unsigned short)((S[i] + k * q) % N);
            q = (gpoly[i] + (long long)j * q) % N;
        }
    }
}

/* ------------------------------------------------------------------ */
/* 復号: S(x) の係数 -> 誤りベクトル. 成功なら重み, 失敗なら -1         */
/* ------------------------------------------------------------------ */
static int hq_bm(const long long *Sy, int ns, long long *C)
{
    long long B[K + 2], Tmp[K + 2];
    memset(C, 0, (K + 2) * sizeof *C);
    memset(B, 0, sizeof B);
    C[0] = 1;
    B[0] = 1;
    int L = 0, m = 1;
    long long b = 1;
    for (int i = 0; i < ns; i++)
    {
        long long d = Sy[i] % N;
        for (int j = 1; j <= L; j++)
            d = (d + C[j] * Sy[i - j]) % N;
        if (d == 0)
        {
            m++;
            continue;
        }
        memcpy(Tmp, C, sizeof Tmp);
        long long coef = d * hq_inv((int)b) % N;
        for (int j = 0; j + m <= K + 1; j++)
            if (B[j])
                C[j + m] = ((C[j + m] - coef * B[j]) % N + N) % N;
        if (2 * L <= i)
        {
            L = i + 1 - L;
            memcpy(B, Tmp, sizeof B);
            b = d;
            m = 1;
        }
        else
            m++;
    }
    return L;
}

static int hq_decode(const unsigned short *S, unsigned short *err)
{
    long long Tm[K], U[K], C[K + 2];
    memset(err, 0, N * sizeof *err);

    /* S(x) の係数 -> 生シンドローム Tm = sum_j e_j a_j^m / g(a_j) (三角変換) */
    for (int m = 0; m < K; m++)
    {
        long long acc = S[K - 1 - m] % N;
        for (int k = 0; k < m; k++)
            acc = (acc + (long long)gpoly[K - m + k] * Tm[k]) % N;
        Tm[m] = (N - acc) % N;
    }

    /* 位置0を除くため T_1.. を使う: U_k = T_{k+1} = sum_{j>=1} (e_j w_j a_j) a_j^k */
    for (int k = 0; k < K - 1; k++)
        U[k] = Tm[k + 1];

    int L = hq_bm(U, K - 1, C);
    if (L > NCAP || C[L] == 0)
        return -1;

    /* Chien 探索: Lambda(1/a)=0 となる a=1..N-1 */
    int roots[K], nr = 0;
    for (int j = 1; j < N; j++)
    {
        long long z = invtab[j], acc = 0;
        for (int i = L; i >= 0; i--)
            acc = (acc * z + C[i]) % N;
        if (acc == 0)
        {
            if (nr >= L)
                return -1;
            roots[nr++] = j;
        }
    }
    if (nr != L)
        return -1;

    /* Forney: Omega = U(z)*Lambda(z) mod z^L,  e_j = -g(a_j) Omega(1/a_j) / Lambda'(1/a_j) */
    long long Om[K];
    for (int i = 0; i < L; i++)
    {
        long long acc = 0;
        for (int k = 0; k <= i; k++)
            acc = (acc + C[k] * U[i - k]) % N;
        Om[i] = acc;
    }
    long long sum_rest = 0;
    for (int t = 0; t < nr; t++)
    {
        int j = roots[t];
        long long z = invtab[j], om = 0, dl = 0;
        for (int i = L - 1; i >= 0; i--)
            om = (om * z + Om[i]) % N;
        for (int i = L; i >= 1; i--)
            dl = (dl * z + (long long)i * C[i]) % N;
        if (dl == 0)
            return -1;
        long long ej = (N - (long long)gval[j] * om % N * hq_inv((int)dl) % N) % N;
        err[j] = (unsigned short)ej;
        sum_rest = (sum_rest + ej * winv[j]) % N;
    }
    /* 位置0: T_0 = sum_j e_j/g(a_j) から */
    err[0] = (unsigned short)(((Tm[0] - sum_rest) % N + N) % N * gval[0] % N);

    /* 検証: 復元した誤りのシンドロームが一致するか */
    unsigned short S2[K];
    hq_synd(err, S2);
    if (memcmp(S, S2, sizeof S2) != 0)
        return -1;
    return hq_weight(err);
}

/* ------------------------------------------------------------------ */
/* 平文 <-> 疎ベクトル m : 位置 NH.. に (バイト+1) を直接置く */
static void hq_make_m(const unsigned char *pt, unsigned short *m)
{
    memset(m, 0, N * sizeof *m);
    for (int i = 0; i < par.pt_len; i++)
        m[par.nh + i] = (unsigned short)(pt[i] + 1);
}

static int hq_read_m(const unsigned short *err, unsigned char *pt)
{
    for (int i = 0; i < par.pt_len; i++)
    {
        int v = err[par.nh + i];
        if (v < 1 || v > 256)
            return 0;
        pt[i] = (unsigned char)(v - 1);
    }
    return 1;
}

/* ------------------------------------------------------------------ */
/* 鍵生成・暗号化・復号                                                */
/* ------------------------------------------------------------------ */
static void hq_keygen(hq_pk *pk, hq_sk *sk)
{
    unsigned short xd[N], hy[N];

    hq_goppa_gen();
    memcpy(pk->g, gpoly, sizeof gpoly);
    memset(pk->h, 0, sizeof pk->h);
    for (int i = 0; i < par.nh; i++)
        pk->h[i] = (unsigned short)rnd_range(N);
    hq_sp_random(&sk->x, par.wx);
    hq_sp_random(&sk->y, par.wy);
    hq_sp_dense(&sk->x, xd);
    hq_mul(pk->h, &sk->y, hy);
    hq_add(xd, hy, pk->s); /* s = x + h*y */
}

static int hq_load_pk(const hq_pk *pk)
{
    memcpy(gpoly, pk->g, sizeof gpoly);
    return hq_tables();
}

static void hq_encrypt(const hq_pk *pk, const unsigned char *pt, hq_ct *ct, hq_dbg *dbg)
{
    static hq_dbg local;
    hq_dbg *d = dbg ? dbg : &local;
    unsigned short r1d[N], hr2[N], sr2[N], ed[N], t1[N];

    hq_load_pk(pk);
    hq_sp_random(&d->r1, par.wr1);
    hq_sp_random(&d->r2, par.wr2);
    hq_sp_random(&d->e, par.we);
    hq_make_m(pt, d->m);

    /* u = r1 + h*r2 */
    hq_sp_dense(&d->r1, r1d);
    hq_mul(pk->h, &d->r2, hr2);
    hq_add(r1d, hr2, ct->u);

    /* v = s*r2 + e + m */
    hq_mul(pk->s, &d->r2, sr2);
    hq_sp_dense(&d->e, ed);
    hq_add(sr2, ed, t1);
    hq_add(t1, d->m, d->v);

    /* s1 = H v */
    hq_synd(d->v, ct->s1);
}

/* 成功 1 / 失敗 0。err_out(N個)に復号した誤りを返す(NULL可) */
static int hq_decrypt(const hq_pk *pk, const hq_sk *sk, const hq_ct *ct,
                      unsigned char *pt, unsigned short *err_out, int *wt_out)
{
    unsigned short uy[N], S2[K], diff[K], err[N];

    hq_load_pk(pk);
    hq_mul(ct->u, &sk->y, uy);
    hq_synd(uy, S2); /* H(u*y) */
    for (int i = 0; i < K; i++)
        diff[i] = (unsigned short)((ct->s1[i] + N - S2[i]) % N); /* H(v - u*y) */

    int w = hq_decode(diff, err);
    if (wt_out)
        *wt_out = w;
    if (err_out)
        memcpy(err_out, err, sizeof err);
    if (w < 0)
        return 0;
    return hq_read_m(err, pt);
}

/* ------------------------------------------------------------------ */
/* 検証                                                                */
/* ------------------------------------------------------------------ */
static int hq_check_par(void)
{
    int noise = par.wx * par.wr2 + par.wr1 * par.wy + par.we;
    if (par.nh < 2 || par.nh >= N)
    {
        fprintf(stderr, "Error: -nh は 2 以上 N-1=%d 以下\n", N - 1);
        return 0;
    }
    if (par.pt_len < 1 || par.pt_len > PT_MAX || par.pt_len > N - par.nh)
    {
        fprintf(stderr, "Error: -m は 1..%d かつ N-NH=%d 以下\n", PT_MAX, N - par.nh);
        return 0;
    }
    if (par.wx > SPMAX || par.wy > SPMAX || par.wr1 > SPMAX || par.wr2 > SPMAX || par.we > SPMAX ||
        par.wx > par.nh || par.wy > par.nh || par.wr1 > par.nh || par.wr2 > par.nh || par.we > par.nh)
    {
        fprintf(stderr, "Error: 疎多項式の重みは min(%d, NH=%d) 以下\n", SPMAX, par.nh);
        return 0;
    }
    if (noise + par.pt_len > NCAP)
    {
        fprintf(stderr, "Error: 誤り重みの上限 %d + %d = %d > NCAP=%d (T=%d)。重みか -m を下げてください\n",
                noise, par.pt_len, noise + par.pt_len, NCAP, T);
        return 0;
    }
    return 1;
}

static void hq_verify(int trials)
{
    static hq_pk pk;
    static hq_sk sk;
    static hq_ct ct;
    static hq_dbg dbg;
    unsigned short xd[N], r1d[N], ed[N], xr2[N], r1y[N], noise[N], errt[N], uy[N], t1[N];
    unsigned short Sv[K], Suy[K], Sd[K], Se[K], errd[N];
    unsigned char pt[PT_MAX], dec[PT_MAX];

    int id_ok = 0, syn_ok = 0, wle_t = 0, wle_cap = 0, dec_ok = 0, dec_eq = 0, pt_ok = 0, pos0 = 0, pos0_ok = 0, overlap = 0;
    int nmin = 1 << 30, nmax = 0, tmin = 1 << 30, tmax = 0;
    long long nsum = 0, tsum = 0;

    printf("N=%d K=%d T=%d NCAP=%d NH=%d  重み(wx,wy,wr1,wr2,we)=(%d,%d,%d,%d,%d)  平文 %d バイト\n",
           N, K, T, NCAP, par.nh, par.wx, par.wy, par.wr1, par.wr2, par.we, par.pt_len);
    printf("雑音 x*r2 - r1*y + e の重み上限 = %d, m の重み = %d, 合計上限 = %d\n",
           par.wx * par.wr2 + par.wr1 * par.wy + par.we, par.pt_len,
           par.wx * par.wr2 + par.wr1 * par.wy + par.we + par.pt_len);

    for (int t = 0; t < trials; t++)
    {
        for (int i = 0; i < par.pt_len; i++)
            pt[i] = (unsigned char)rnd_range(256);
        hq_keygen(&pk, &sk);
        hq_encrypt(&pk, pt, &ct, &dbg);

        /* 真の誤り = x*r2 - r1*y + e + m */
        hq_sp_dense(&sk.x, xd);
        hq_sp_dense(&dbg.r1, r1d);
        hq_sp_dense(&dbg.e, ed);
        hq_mul(xd, &dbg.r2, xr2);
        hq_mul(r1d, &sk.y, r1y);
        hq_sub(xr2, r1y, t1);
        hq_add(t1, ed, noise);
        hq_add(noise, dbg.m, errt);

        /* 1. v - u*y == x*r2 - r1*y + e + m */
        hq_mul(ct.u, &sk.y, uy);
        hq_sub(dbg.v, uy, t1);
        id_ok += (memcmp(t1, errt, sizeof t1) == 0);

        /* 2. H(v) - H(u*y) == H(誤り)  (s1 = H v) */
        hq_synd(dbg.v, Sv);
        hq_synd(uy, Suy);
        hq_synd(errt, Se);
        int same = (memcmp(Sv, ct.s1, sizeof Sv) == 0);
        for (int i = 0; i < K; i++)
        {
            Sd[i] = (unsigned short)((Sv[i] + N - Suy[i]) % N);
            if (Sd[i] != Se[i])
                same = 0;
        }
        syn_ok += same;

        /* 3. 重み */
        int wn = hq_weight(noise), wt = hq_weight(errt);
        wle_t += (wt <= T);
        wle_cap += (wt <= NCAP);
        if (wn < nmin) nmin = wn;
        if (wn > nmax) nmax = wn;
        if (wt < tmin) tmin = wt;
        if (wt > tmax) tmax = wt;
        nsum += wn;
        tsum += wt;
        pos0 += (errt[0] != 0);
        for (int i = par.nh; i < N; i++)
            if (noise[i])
            {
                overlap++;
                break;
            }

        /* 4. 復号 */
        int wdec = -1;
        memset(dec, 0, sizeof dec);
        int ok = hq_decrypt(&pk, &sk, &ct, dec, errd, &wdec);
        if (wdec >= 0)
        {
            dec_ok++;
            dec_eq += (memcmp(errd, errt, sizeof errd) == 0);
            if (errt[0] != 0)
                pos0_ok++;
        }
        pt_ok += (ok && memcmp(pt, dec, par.pt_len) == 0);
    }

    printf("[1] v - u*y == x*r2 - r1*y + e + m            : %d/%d\n", id_ok, trials);
    printf("[2] s1=H v かつ H(v) - H(u*y) == H(誤り)       : %d/%d\n", syn_ok, trials);
    printf("[3] 雑音の重み 最小/平均/最大                  : %d / %.1f / %d\n", nmin, (double)nsum / trials, nmax);
    printf("    誤り全体(雑音+m)の重み 最小/平均/最大      : %d / %.1f / %d\n", tmin, (double)tsum / trials, tmax);
    printf("    重み <= T(=%d)                             : %d/%d\n", T, wle_t, trials);
    printf("    重み <= NCAP(=%d)                          : %d/%d\n", NCAP, wle_cap, trials);
    printf("    雑音が m の位置(NH..N-1)に乗った回数        : %d\n", overlap);
    printf("[4] 誤り位置0に雑音が乗った回数                 : %d (うち復号成功 %d)\n", pos0, pos0_ok);
    printf("    シンドロームから誤りを復号できた            : %d/%d (真の誤りと一致 %d)\n", dec_ok, trials, dec_eq);
    printf("[5] 平文が一致                                  : %d/%d\n", pt_ok, trials);
}

/* ------------------------------------------------------------------ */
/* ------------------------------------------------------------------ */
/* 復号失敗確率 (DFR)                                                  */
/*   失敗の要因は次の2つだけで、どちらも構成上 起きない:                 */
/*   (1) 誤り重み > 訂正限界 NCAP : 雑音の重み上限 + m の重み <= NCAP を  */
/*       起動時に検査している。MDS 符号なので重み <= NCAP なら復号は必ず成功。*/
/*   (2) 雑音が m の位置に乗って平文が壊れる : 雑音の台は 0..NH-1, m の台は */
/*       NH..N-1 で重ならない。                                           */
/*   ここでは (1)(2) を雑音を疎演算で作って大量に確かめる。               */
/*   実際の復号まで含めた確認は --verify。                                */
/* ------------------------------------------------------------------ */
static void hq_dfr(long long trials)
{
    static hq_sp x, y, r1, r2, e;
    static long long nz[N];
    long long over_cap = 0, overlap = 0, wsum = 0;
    int wmax = 0;
    int bound = par.wx * par.wr2 + par.wr1 * par.wy + par.we;

    printf("N=%d K=%d T=%d NCAP=%d NH=%d  重み(wx,wy,wr1,wr2,we)=(%d,%d,%d,%d,%d)  平文 %d バイト\n",
           N, K, T, NCAP, par.nh, par.wx, par.wy, par.wr1, par.wr2, par.we, par.pt_len);
    printf("誤り重みの上限 %d + %d = %d <= NCAP=%d\n", bound, par.pt_len, bound + par.pt_len, NCAP);

    for (long long t = 0; t < trials; t++)
    {
        hq_sp_random(&x, par.wx);
        hq_sp_random(&y, par.wy);
        hq_sp_random(&r1, par.wr1);
        hq_sp_random(&r2, par.wr2);
        hq_sp_random(&e, par.we);
        memset(nz, 0, sizeof nz);
        for (int a = 0; a < x.n; a++)
            for (int b = 0; b < r2.n; b++)
                nz[(x.pos[a] + r2.pos[b]) % par.nh] += (long long)x.val[a] * r2.val[b];
        for (int a = 0; a < r1.n; a++)
            for (int b = 0; b < y.n; b++)
                nz[(r1.pos[a] + y.pos[b]) % par.nh] -= (long long)r1.val[a] * y.val[b];
        for (int a = 0; a < e.n; a++)
            nz[e.pos[a]] += e.val[a];

        int w = 0, hit = 0;
        for (int i = 0; i < N; i++)
        {
            nz[i] = ((nz[i] % N) + N) % N;
            if (nz[i])
            {
                w++;
                if (i >= par.nh)
                    hit = 1;
            }
        }
        wsum += w;
        if (w > wmax)
            wmax = w;
        over_cap += (w + par.pt_len > NCAP);
        overlap += hit;
    }
    printf("試行 %lld 回, 雑音の重み 平均 %.1f / 最大 %d (上限 %d)\n", trials, (double)wsum / trials, wmax, bound);
    printf("誤り重みが NCAP を超えた回数          : %lld\n", over_cap);
    printf("雑音が m の位置(NH..N-1)に乗った回数 : %lld\n", overlap);
    printf("=> 復号失敗確率 DFR = 0 (どちらの要因も構成上 起きない)\n");
}

static void print_usage(const char *prog)
{
    printf("Usage: %s [options] [plaintext]\n", prog);
    printf("  --verify [n]   式・重み・復号の検証を n 回(既定100)\n");
    printf("  --dfr [n]      復号失敗の要因(重み超過・雑音と平文の衝突)を n 回調べる (既定 1000000)\n");
    printf("  -m LEN         平文バイト数 (既定 %d, 最大 %d, N-NH 以下)\n", par.pt_len, PT_MAX);
    printf("  -nh NH         環 X^NH - 1 の次数 (既定 %d, N=%d 未満)\n", par.nh, N);
    printf("  -wx/-wy/-wr1/-wr2/-we W   疎多項式 x,y,r1,r2,e の重み\n");
    printf("  -h, --help     このヘルプ\n");
}

/* 平文・暗号文を確認用に表示する。係数ベクトルは全要素を表示する。 */
static void print_bytes_hex(const char *label, const unsigned char *v, size_t n)
{
    printf("%s (%zu byte, hex):", label, n);
    for (size_t i = 0; i < n; i++)
    {
        if (i % 16 == 0) printf("\n  ");
        printf("%02X ", (unsigned int)v[i]);
    }
    printf("\n");
}

static void print_u16_vector(const char *label, const unsigned short *v, int n)
{
    printf("%s (length=%d):", label, n);
    for (int i = 0; i < n; i++)
    {
        if (i % 12 == 0) printf("\n  [%d] ", i);
        printf("%u ", (unsigned int)v[i]);
    }
    printf("\n");
}

static int need_int(int argc, char **argv, int *i, int *out)
{
    if (*i + 1 >= argc)
    {
        fprintf(stderr, "Error: %s に値がありません\n", argv[*i]);
        return 0;
    }
    char *end = NULL;
    long v = strtol(argv[*i + 1], &end, 10);
    if (*argv[*i + 1] == '\0' || *end != '\0' || v < 0)
    {
        fprintf(stderr, "Error: %s の値が不正です: %s\n", argv[*i], argv[*i + 1]);
        return 0;
    }
    *out = (int)v;
    (*i)++;
    return 1;
}

int main(int argc, char **argv)
{
    int do_verify = 0, do_dfr = 0, trials = 100;
    long long dfr_trials = 1000000;
    const char *msg = "Hello, HQC-style PKE with ring X^NH-1!";

    srand(rnd32());
    for (int i = 1; i < argc; i++)
    {
        if (!strcmp(argv[i], "-h") || !strcmp(argv[i], "--help"))
        {
            print_usage(argv[0]);
            return 0;
        }
        else if (!strcmp(argv[i], "--verify"))
        {
            do_verify = 1;
            if (i + 1 < argc && argv[i + 1][0] >= '0' && argv[i + 1][0] <= '9')
                if (!need_int(argc, argv, &i, &trials))
                    return 2;
        }
        else if (!strcmp(argv[i], "--dfr"))
        {
            do_dfr = 1;
            if (i + 1 < argc && argv[i + 1][0] >= '0' && argv[i + 1][0] <= '9')
            {
                int tmp = 0;
                if (!need_int(argc, argv, &i, &tmp))
                    return 2;
                dfr_trials = tmp;
            }
        }
        else if (!strcmp(argv[i], "-m")) { if (!need_int(argc, argv, &i, &par.pt_len)) return 2; }
        else if (!strcmp(argv[i], "-nh")) { if (!need_int(argc, argv, &i, &par.nh)) return 2; }
        else if (!strcmp(argv[i], "-wx")) { if (!need_int(argc, argv, &i, &par.wx)) return 2; }
        else if (!strcmp(argv[i], "-wy")) { if (!need_int(argc, argv, &i, &par.wy)) return 2; }
        else if (!strcmp(argv[i], "-wr1")) { if (!need_int(argc, argv, &i, &par.wr1)) return 2; }
        else if (!strcmp(argv[i], "-wr2")) { if (!need_int(argc, argv, &i, &par.wr2)) return 2; }
        else if (!strcmp(argv[i], "-we")) { if (!need_int(argc, argv, &i, &par.we)) return 2; }
        else if (argv[i][0] == '-')
        {
            fprintf(stderr, "Error: 不明なオプション %s\n", argv[i]);
            print_usage(argv[0]);
            return 2;
        }
        else
            msg = argv[i];
    }
    if (!hq_check_par())
        return 2;

    if (do_verify)
    {
        hq_verify(trials);
        return 0;
    }
    if (do_dfr)
    {
        hq_dfr(dfr_trials);
        return 0;
    }

    static hq_pk pk;
    static hq_sk sk;
    static hq_ct ct;
    unsigned char pt[PT_MAX] = {0}, dec[PT_MAX] = {0};
    unsigned short recovered[N];
    size_t input_len = strlen(msg);
    size_t copied_len = input_len > (size_t)par.pt_len ? (size_t)par.pt_len : input_len;
    memcpy(pt, msg, copied_len);

    printf("固定パラメータ: N=%d K=%d T=%d NCAP=%d\n", N, K, T, NCAP);
    printf("実行時パラメータ: NH=%d, 平文ベクトル長=%d, 重み(wx,wy,wr1,wr2,we)=(%d,%d,%d,%d,%d)\n",
           par.nh, par.pt_len, par.wx, par.wy, par.wr1, par.wr2, par.we);
    printf("入力文字列長=%zu byte, 実際にコピーした長さ=%zu byte, 平文領域=%d 要素\n",
           input_len, copied_len, par.pt_len);
    print_bytes_hex("[PLAINTEXT INPUT]", pt, copied_len);
    printf("雑音重み上限=%d, 誤りベクトル重み上限=%d\n",
           par.wx * par.wr2 + par.wr1 * par.wy + par.we,
           par.wx * par.wr2 + par.wr1 * par.wy + par.we + par.pt_len);
    hq_keygen(&pk, &sk);
    printf("[KEYGEN] 公開鍵 (g, h, s=x+h*y)  秘密鍵 y (重み %d)\n", sk.y.n);
    hq_encrypt(&pk, pt, &ct, NULL);
    printf("[ENC] 暗号文 c=(s1,u) = %d + %d 個 (mod %d) 約 %.0f バイト\n", K, par.nh, N,
           (K + par.nh) * 10.14 / 8.0);
    print_u16_vector("[CIPHERTEXT s1]", ct.s1, K);
    print_u16_vector("[CIPHERTEXT u]", ct.u, par.nh);

    int wt = -1;
    int ok = hq_decrypt(&pk, &sk, &ct, dec, recovered, &wt);
    printf("[DEC] %s  復号した誤りの重み=%d (訂正上限 NCAP=%d)\n",
           ok ? "OK" : "FAIL", wt, NCAP);
    if (wt >= 0)
    {
        int recovered_total = hq_weight(recovered);
        int recovered_noise = hq_weight_range(recovered, 0, par.nh);
        int recovered_plain = hq_weight_range(recovered, par.nh, par.pt_len);
        printf("[RECOVERED VECTOR] 全長=%d, 非零要素数=%d (重み)\n", N, recovered_total);
        printf("[RECOVERED VECTOR] 雑音領域[0,%d): 重み=%d\n", par.nh, recovered_noise);
        printf("[RECOVERED VECTOR] 平文領域[%d,%d): 重み=%d / 長さ=%d\n",
               par.nh, par.nh + par.pt_len, recovered_plain, par.pt_len);
    }
    printf("[CHECK] plaintext match = %d\n", ok && memcmp(pt, dec, par.pt_len) == 0);
    if (ok)
    {
        print_bytes_hex("[DECRYPTED PLAINTEXT]", dec, par.pt_len);
        printf("[DECRYPTED PLAINTEXT TEXT] \"%.*s\"\n", par.pt_len, dec);
        printf("[OUTPUT] 復元平文領域長=%d byte, 入力文字列の実長=%zu byte\n",
               par.pt_len, input_len);
    }
    return 0;
}
