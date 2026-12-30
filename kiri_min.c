/* kiri_min.c -- 実際の共通鍵Goppa暗号処理だけを残した整理版 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <assert.h>

/* この版では mat/ma の巨大な実験用行列を使わない */
#ifndef PKE_NO_MAT
#define PKE_NO_MAT
#endif
#include "global-p.h"
#include "struct.h"

#ifndef PT_LEN
#define PT_LEN 64
#endif
#define RND_LEN PT_LEN
#if (PT_LEN + RND_LEN) > T
#error "2*PT_LEN must be <= T (=K/2). Increase K in global-p.h"
#endif

static unsigned short gpoly[K + 1];

typedef struct { vec f, g, h; } ymo;

int deg(vec a)
{
    int i, n = 0, flg = 0;

    for (i = 0; i < DEG; i++)
    {
        if (a.x[i] > 0)
        {
            n = i;
            flg = 1;
        }
    }
    if (flg == 0)
        return 0;

    return n;
}


vec vadd(vec a, vec b)
{
    int i;
    vec c = {0};

    for (i = 0; i < DEG; i++)
        c.x[i] = (a.x[i] + b.x[i]) % N;

    return c;
}

int vis_zero(vec a)
{
    for (int i = 0; i < DEG; i++)
    {
        if ((a.x[i] % N) != 0)
            return 0;
    }
    return 1;
}


unsigned short oinv(unsigned short a, unsigned short n)
{
    unsigned short i;

    if (a == 0)
        return 0;
    if (a == 1)
        return 1;
    for (i = 2; i < n; i++)
    {
        if ((i * a) % n == 1)
            return i;
    }
    printf("no return\n");
    exit(1);
}

vec vmul(vec a, vec b)
{
    int i, j, k, l;
    vec c = {0};
    k = deg(a);
    l = deg(b);

    for (i = 0; i < k + 1; i++)
    {
        for (j = 0; j < l + 1; j++)
        {
            if (i + j < DEG)
            {
                c.x[i + j] += (a.x[i] * b.x[j]) % N;
                c.x[i + j] %= N;
            }
        }
    }

    return c;
}


vec pmul(vec a, vec b)
{
    int i, j, k, l;
    vec c = {0};

    k = deg(a) + 1;
    l = deg(b) + 1;

    for (i = 0; i < k; i++)
    {
        for (j = 0; j < l; j++)
            if (a.x[i] > 0 && i + j < DEG)
                c.x[i + j] = (c.x[i + j] + a.x[i] * b.x[j]) % N;
    }
    return c;
}


ymo bm_itr(unsigned short s[])
{
    vec U1[2][2] = {0}, U2[2][2][2] = {0};
    int m = 0, d = 0, p = 0, myu = 0;
    ymo t = {0};

    U2[0][0][0].x[0] = 1;
    U2[0][1][1].x[0] = 1;

    for (m = 0; m < K; m++)
    {
        d = deg(U2[0][0][0]);
        p = 2 * d - m - 1;
        myu = 0;
        for (int i = 0; i <= d; i++)
            myu = (myu + U2[0][0][0].x[i] * s[i + (m - d)]) % N;

        memset(U1, 0, sizeof(U1));
        if (myu == 0 || p >= 0)
        {
            U1[0][0].x[0] = 1;
            if (p >= 0 && p < DEG)
                U1[0][1].x[p] = (unsigned short)((N - (myu % N)) % N);
            U1[1][1].x[0] = 1;
        }
        else if (myu > 0 && p < 0)
        {
            p = -p;
            if (p < DEG)
                U1[0][0].x[p] = 1;
            U1[0][1].x[0] = (unsigned short)((N - (myu % N)) % N);
            U1[1][0].x[0] = oinv((unsigned short)myu, N);
        }
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++)
                for (int k = 0; k < 2; k++)
                    U2[1][i][j] = vadd(U2[1][i][j], pmul(U1[i][k], U2[0][k][j]));

        memcpy(U2[0], U2[1], sizeof(U2[0]));
        memset(U2[1], 0, sizeof(U2[1]));
    }
    t.f = U2[0][0][0];
    t.g = U2[0][1][0];
    t.h = U2[0][0][1];
    if (deg(t.f) <= T)
        return t;
    fprintf(stderr, "BM: locator degree exceeds correction limit\n");
    exit(1);
}

vec vrev(vec f)
{
    vec r = {0};
    int d = deg(f);
    for (int i = 0; i <= d; i++)
    {
        r.x[d - i] = f.x[i];
    }
    return r;
}

static vec vderiv(vec f)
{
    vec df = {0};
    int d = deg(f);
    for (int i = 1; i <= d; i++)
    {
        long long v = (long long)f.x[i] * i;
        df.x[i - 1] = (unsigned short)(v % N);
    }
    return df;
}

static vec vtrunc(vec f, int trunc_len)
{
    vec r = {0};
    int limit = (DEG < trunc_len) ? DEG : trunc_len;
    for (int i = 0; i < limit; i++)
        r.x[i] = (unsigned short)(f.x[i] % N);
    return r;
}

static unsigned short veval(vec f, int x_val)
{
    long long acc = 0;
    for (int i = deg(f); i >= 0; --i)
        acc = (acc * (x_val % N) + f.x[i]) % N;
    return (unsigned short)acc;
}

int ainv(int a, int mod)
{
    int t = 0, newt = 1;
    int r = mod, newr = a % mod;
    if (newr < 0)
        newr += mod;
    while (newr != 0)
    {
        int q = r / newr;
        int tmp = t - q * newt;
        t = newt;
        newt = tmp;
        tmp = r - q * newr;
        r = newr;
        newr = tmp;
    }
    if (r != 1)
        return -1;
    if (t < 0)
        t += mod;
    return t;
}

void synd_goppa(const unsigned short *e, const unsigned short *g, int t, unsigned short *S)
{
    memset(S, 0, t * sizeof *S);
    for (int j = 0; j < N; j++)
    {
        if (!e[j]) continue;
        long long ga = 0;                       /* g(a) を Horner で */
        for (int i = t; i >= 0; i--) ga = (ga * j + g[i]) % N;
        long long c = (long long)e[j] * ainv((int)ga, N) % N;
        long long k = (N - c) % N, q = g[t];    /* q_a の最高次係数 */
        for (int i = t - 1; i >= 0; i--)
        {
            S[i] = (S[i] + k * q) % N;
            q = (g[i] + (long long)j * q) % N;
        }
    }
}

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

static void sk_keygen(void)
{
    for (;;)
    {
        for (int i = 0; i < K; i++)
            gpoly[i] = (unsigned short)rnd_range(N);
        gpoly[K] = 1;

        int ok = 1;
        for (int a = 0; a < N && ok; a++)
        {
            long long acc = 0;
            for (int i = K; i >= 0; i--)
                acc = (acc * a + gpoly[i]) % N;
            if (acc == 0)
                ok = 0;
        }
        if (ok)
            break;
    }
}


unsigned short mltn2(int exp, int base)
{
    long long res = 1;
    for (int i = 0; i < exp; i++)
        res = (res * base) % MOD;
    return (unsigned short)res%MOD;
}

int pack64(const uint64_t *src, unsigned b,
           unsigned k, uint64_t *packed)
{
    if (!src || !packed || b == 0 || b > 64 ||
        k == 0 || (uint64_t)b * k > 64)
        return 0;

    uint64_t mask =
        (b == 64) ? UINT64_MAX :
        ((UINT64_C(1) << b) - 1);

    uint64_t result = 0;

    for (unsigned i = 0; i < k; i++) {
        if (src[i] > mask)
            return 0;

        result |= src[i] << (i * b);
    }

    *packed = result;
    return 1;
}

int unpack64(uint64_t packed, unsigned b,
             unsigned k, uint64_t *dst)
{
    if (!dst || b == 0 || b > 64 ||
        k == 0 || (uint64_t)b * k > 64)
        return 0;

    uint64_t mask =
        (b == 64) ? UINT64_MAX :
        ((UINT64_C(1) << b) - 1);

    for (unsigned i = 0; i < k; i++) {
        dst[i] = (packed >> (i * b)) & mask;
    }

    return 1;
}

static void sk_encrypt(const unsigned char m[PT_LEN], unsigned short s[K])
{
    static unsigned short v[N];
    memset(v, 0, sizeof v);

    for (int i = 0; i < PT_LEN; i++)
        v[1 + i] = ainv(mltn2(5, (unsigned short)(m[i] + 1)), MOD);
    
    for (int c = 0; c < RND_LEN;)
    {
        int p = N / 2 + rnd_range(N - N / 2);    /* 後半のランダム位置 */
        if (v[p] == 0)
        {
            v[p] = (unsigned short)(1 + rnd_range(N - 1));
            c++;
        }
    }
    synd_goppa(v, gpoly, K, s);
}

static void synd_to_raw(const unsigned short s[K], unsigned short T_[K])
{
    for (int m = 0; m < K; m++)
    {
        long long acc = s[K - 1 - m] % N;
        for (int k = 0; k < m; k++)
            acc = (acc + (long long)gpoly[K - m + k] * T_[k]) % N;
        T_[m] = (unsigned short)((N - acc) % N);
    }
}

static vec forney_goppa(vec bmf, vec syn_raw, const int positions[], int cnt)
{
    vec e_est = {0};
    vec lam = bmf;
    unsigned short c0 = (unsigned short)(lam.x[0] % N);
    if (c0 == 0)
    {
        printf("  [FORNEY2] Lambda(0)=0 : 位置0が含まれる等で正規化不可\n");
        return e_est;
    }
    unsigned short ic = oinv(c0, N);
    for (int i = 0; i < DEG; i++)
        lam.x[i] = (unsigned short)(((long long)lam.x[i] * ic) % N);

    vec om = vtrunc(vmul(syn_raw, lam), K);
    vec dl = vderiv(lam);

    for (int k = 0; k < cnt; k++)
    {
        int a = positions[k];
        if (a == 0)
            continue;
        unsigned short ia  = oinv((unsigned short)a, N);
        long long num = veval(om, ia);
        long long den = veval(dl, ia);
        long long ga = 0;
        for (int i = K; i >= 0; --i)
            ga = (ga * a + gpoly[i]) % N;
        if (ga == 0) continue;
        long long wk = ainv((int)ga, N); /* 1/g(a) */
        if (den == 0 || wk == 0)
        {
            printf("  [FORNEY2 WARN] pos=%d で分母0\n", a);
            continue;
        }
        long long val = num * oinv((unsigned short)den, N) % N;
        val = val * oinv((unsigned short)wk, N) % N;
        val = val * a % N;
        val = (N - val) % N;
        e_est.x[a] = (unsigned short)val;
    }
    return e_est;
}

static int sk_decrypt(const unsigned short s[K], unsigned char pt[PT_LEN])
{
    vec raw = {0}, sv = {0};
    unsigned short T_[K];
    synd_to_raw(s, T_);
    for (int i = 0; i < K; i++)
    {
        raw.x[i] = T_[i];
        sv.x[K - 1 - i] = T_[i];    /* bm_itr は逆順で受け取る */
    }
    if (vis_zero(raw))
        return 0;                   /* v≠0 のはずなのでここに来たら異常 */

    ymo bm = bm_itr(sv.x);
    vec lambda = vrev(bm.f);
    int positions[N], cnt = 0;
    for (int i = 0; i < N; i++)
        if (veval(lambda, i) == 0)
            positions[cnt++] = i;
    if (cnt != deg(bm.f))
    {
        printf("  [DECRYPT] 根の数 %d != deg %d : 復号失敗\n", cnt, deg(bm.f));
        return 0;
    }

    vec e = forney_goppa(bm.f, raw, positions, cnt);

    /* 検証: 復元した v から定義式で s を作り直して一致するか */
    static unsigned short s2[K];
    synd_goppa(e.x, gpoly, K, s2);
    if (memcmp(s, s2, sizeof(s2)) != 0)
    {
        printf("  [DECRYPT] 再暗号化チェック不一致 : 復号失敗\n");
        return 0;
    }
    for (int i = 0; i < PT_LEN; i++)
    {
        unsigned short x = e.x[1 + i];
        if (x < 1 || x > MOD)
            return 0;
        int d = ainv(5, MOD - 1);
        /* x = y^(-5) なので、ainv(x, MOD) = y^5。それを d 乗すると y に戻る */
        unsigned short y = mltn2(d, ainv(x, MOD));
        pt[i] = (unsigned short)(y - 1);
    }
    return 1;
}

int main(int argc, char **argv)
{
    srand(rnd32());
    unsigned char pt[PT_LEN] = {0}, dec[PT_LEN] = {0};
    const char *msg = (argc > 1) ? argv[1] : "Hello, Goppa secret-key cipher!";
    size_t len = strlen(msg);
    if (len > PT_LEN) len = PT_LEN;
    memcpy(pt, msg, len);

    printf("N=%d K=%d T=%d PT_LEN=%d RND_LEN=%d\n", N, K, T, PT_LEN, RND_LEN);
    sk_keygen();
    static unsigned short s[K];
    sk_encrypt(pt, s);
    printf("[ENC] ciphertext = %d symbols\n", K);
    int ok = sk_decrypt(s, dec);
    printf("[DEC] %s : \"%.*s\"\n", ok ? "OK" : "FAIL", PT_LEN, dec);
    printf("[CHECK] plaintext match = %d\n", ok && memcmp(pt, dec, PT_LEN) == 0);
    return ok ? 0 : 1;
}
