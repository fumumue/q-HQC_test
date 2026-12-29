#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <assert.h>

#include "global-p.h"
#include "struct.h"
#include "chash-p.c"

typedef struct
{
    vec f;
    vec g;
    vec h;
} ymo;

static int deg(vec a)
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
    return flg ? n : 0;
}

static vec vadd(vec a, vec b)
{
    vec c = {0};
    for (int i = 0; i < DEG; i++)
        c.x[i] = (unsigned short)((a.x[i] + b.x[i]) % N);
    return c;
}

static int vis_zero(vec a)
{
    for (int i = 0; i < DEG; i++)
    {
        if ((a.x[i] % N) != 0)
            return 0;
    }
    return 1;
}

static vec vmul(vec a, vec b)
{
    vec c = {0};
    int k = deg(a);
    int l = deg(b);
    for (int i = 0; i <= k; i++)
    {
        for (int j = 0; j <= l; j++)
        {
            if (i + j < DEG)
                c.x[i + j] = (unsigned short)((c.x[i + j] + (long long)a.x[i] * b.x[j]) % N);
        }
    }
    return c;
}

static vec vrev(vec f)
{
    vec r = {0};
    int d = deg(f);
    for (int i = 0; i <= d; i++)
        r.x[d - i] = f.x[i];
    return r;
}

static vec vderiv(vec f)
{
    vec df = {0};
    int d = deg(f);
    for (int i = 1; i <= d; i++)
        df.x[i - 1] = (unsigned short)(((long long)f.x[i] * i) % N);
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
    int d = deg(f);
    for (int i = 0; i <= d; i++)
    {
        if (f.x[i] == 0)
            continue;
        acc = (acc + (long long)f.x[i] * mltn(i, x_val)) % N;
    }
    return (unsigned short)(acc % N);
}

static int ainv(int a, int mod)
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

static vec pmul(vec a, vec b)
{
    vec c = {0};
    int k = deg(a) + 1;
    int l = deg(b) + 1;
    for (int i = 0; i < k; i++)
    {
        for (int j = 0; j < l; j++)
            if (a.x[i] > 0 && i + j < DEG)
                c.x[i + j] = (unsigned short)((c.x[i + j] + (long long)a.x[i] * b.x[j]) % N);
    }
    return c;
}

static ymo bm_itr(unsigned short s[])
{
    vec U1[2][2] = {0}, U2[2][2][2] = {0};
    ymo t = {0};

    U2[0][0][0].x[0] = 1;
    U2[0][1][1].x[0] = 1;

    for (int m = 0; m < K; m++)
    {
        int d = deg(U2[0][0][0]);
        int p = 2 * d - m - 1;
        long long myu = 0;
        for (int i = 0; i <= d; i++)
            myu = (myu + (long long)U2[0][0][0].x[i] * s[i + (m - d)]) % N;

        memset(U1, 0, sizeof(U1));
        if (myu == 0 || p >= 0)
        {
            U1[0][0].x[0] = 1;
            if (p >= 0 && p < DEG)
                U1[0][1].x[p] = (unsigned short)((N - (myu % N)) % N);
            U1[1][1].x[0] = 1;
        }
        else
        {
            p = -p;
            if (p < DEG)
                U1[0][0].x[p] = 1;
            U1[0][1].x[0] = (unsigned short)((N - (myu % N)) % N);
            int inv_myu = ainv((int)myu, N);
            U1[1][0].x[0] = (unsigned short)(inv_myu < 0 ? 0 : inv_myu);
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
    t.f = U2[1][0][0];
    exit(1);
}

static void synd_goppa(const unsigned short *e, const unsigned short *g, int t, unsigned short *S)
{
    memset(S, 0, (size_t)t * sizeof *S);
    for (int j = 0; j < N; j++)
    {
        if (!e[j])
            continue;
        long long ga = 0;
        for (int i = t; i >= 0; i--)
            ga = (ga * j + g[i]) % N;
        int inv_ga = ainv((int)ga, N);
        if (inv_ga < 0)
            continue;
        long long c = (long long)e[j] * inv_ga % N;
        long long k = (N - c) % N, q = g[t];
        for (int i = t - 1; i >= 0; i--)
        {
            S[i] = (unsigned short)((S[i] + k * q) % N);
            q = (g[i] + (long long)j * q) % N;
        }
    }
}

static vec forney_goppa(vec bmf, vec syn_raw, const int positions[], int cnt)
{
    vec e_est = {0};
    vec lam = bmf;
    int c0 = lam.x[0] % N;
    int ic = ainv(c0, N);
    if (c0 == 0 || ic < 0)
        return e_est;

    for (int i = 0; i < DEG; i++)
        lam.x[i] = (unsigned short)(((long long)lam.x[i] * ic) % N);

    vec om = vtrunc(vmul(syn_raw, lam), K);
    vec dl = vderiv(lam);

    for (int k = 0; k < cnt; k++)
    {
        int a = positions[k];
        if (a == 0)
            continue;
        int ia = ainv(a, N);
        long long num = veval(om, ia);
        long long den = veval(dl, ia);
        long long wk = mat[a][0] % N;
        int inv_den = ainv((int)den, N);
        int inv_wk = ainv((int)wk, N);
        if (den == 0 || wk == 0 || inv_den < 0 || inv_wk < 0)
            continue;

        long long val = num * inv_den % N;
        val = val * inv_wk % N;
        val = val * a % N;
        val = (N - val) % N;
        e_est.x[a] = (unsigned short)val;
    }
    return e_est;
}

#ifndef PT_LEN
#define PT_LEN 64
#endif
#define RND_LEN PT_LEN
#if (PT_LEN + RND_LEN) > T
#error "2*PT_LEN must be <= T (=K/2). Increase K in global-p.h"
#endif

static unsigned short gpoly[K + 1];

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

static void pke_keygen(void)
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
    for (int a = 0; a < N; a++)
    {
        long long acc = 0;
        for (int i = K; i >= 0; i--)
            acc = (acc * a + gpoly[i]) % N;
        int inv = ainv((int)acc, N);
        mat[a][0] = (unsigned short)(inv < 0 ? 0 : inv);
    }
}

static void pke_encrypt(const unsigned char m[PT_LEN], unsigned short s[K], unsigned short out_v[N])
{
    static unsigned short v[N];
    memset(v, 0, sizeof v);

    for (int i = 0; i < PT_LEN; i++)
        v[1 + i] = (unsigned short)(m[i] + 1);

    for (int c = 0; c < RND_LEN;)
    {
        int p = N / 2 + rnd_range(N - N / 2);
        if (v[p] == 0)
        {
            v[p] = (unsigned short)(1 + rnd_range(N - 1));
            c++;
        }
    }
    if (out_v)
        memcpy(out_v, v, sizeof v);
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

static int pke_decrypt(const unsigned short s[K], unsigned char pt[PT_LEN])
{
    vec raw = {0}, sv = {0};
    unsigned short T_[K];

    synd_to_raw(s, T_);
    for (int i = 0; i < K; i++)
    {
        raw.x[i] = T_[i];
        sv.x[K - 1 - i] = T_[i];
    }
    if (vis_zero(raw))
        return 0;

    ymo bm = bm_itr(sv.x);
    vec lambda = vrev(bm.f);
    int positions[N], cnt = 0;
    for (int i = 0; i < N; i++)
        if (veval(lambda, i) == 0)
            positions[cnt++] = i;
    if (cnt != deg(bm.f))
        return 0;

    vec e = forney_goppa(bm.f, raw, positions, cnt);

    static unsigned short s2[K];
    synd_goppa(e.x, gpoly, K, s2);
    if (memcmp(s, s2, sizeof(s2)) != 0)
        return 0;

    for (int i = 0; i < PT_LEN; i++)
    {
        unsigned short x = e.x[1 + i];
        if (x < 1 || x > 256)
            return 0;
        pt[i] = (unsigned char)(x - 1);
    }
    return 1;
}

static void print_nonzero_u16(const char *label, const unsigned short *arr, int len)
{
    int cnt = 0;
    printf("%s (nonzero):\n", label);
    for (int i = 0; i < len; i++)
    {
        if (arr[i] != 0)
        {
            printf("  (%d: %u)", i, arr[i]);
            cnt++;
            if (cnt % 8 == 0)
                printf("\n");
        }
    }
    if (cnt % 8 != 0)
        printf("\n");
    printf("  -> count = %d\n", cnt);
}

static void print_nonzero_pt(const char *label, const unsigned char *pt, int len)
{
    int cnt = 0;
    printf("%s (nonzero):\n", label);
    for (int i = 0; i < len; i++)
    {
        if (pt[i] != 0)
        {
            printf("  (i=%d, pos=%d: %u [enc=%u])", i, 1 + i, pt[i], (unsigned)(pt[i] + 1));
            cnt++;
            if (cnt % 4 == 0)
                printf("\n");
        }
    }
    if (cnt % 4 != 0)
        printf("\n");
    printf("  -> count = %d\n", cnt);
}

int main(int argc, char **argv)
{
    srand(rnd32());

    unsigned char pt[PT_LEN] = {0}, dec[PT_LEN] = {0};
    const char *msg = (argc > 1) ? argv[1] : "Hello, Niederreiter PKE!";
    size_t ml = strlen(msg);
    memcpy(pt, msg, ml > PT_LEN ? PT_LEN : ml);

    printf("N=%d K=%d T=%d PT_LEN=%d RND_LEN=%d\n", N, K, T, PT_LEN, RND_LEN);
    print_nonzero_pt("[PLAINTEXT]", pt, PT_LEN);

    pke_keygen();

    static unsigned short s[K];
    static unsigned short err_v[N];
    pke_encrypt(pt, s, err_v);

    print_nonzero_u16("[ERROR_VECTOR v]", err_v, N);

    printf("[CIPHERTEXT s[0..%d]]:\n", K - 1);
    for (int i = 0; i < K; i++)
    {
        printf(" %5u", s[i]);
        if ((i + 1) % 8 == 0 || i + 1 == K)
            printf("\n");
    }

    int ok = pke_decrypt(s, dec);
    printf("[DEC] %s : \"%.*s\"\n", ok ? "OK" : "FAIL", PT_LEN, dec);
    printf("[CHECK] plaintext match = %d\n", ok && memcmp(pt, dec, PT_LEN) == 0);
    return 0;
}
