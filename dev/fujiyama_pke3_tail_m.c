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

#ifndef PT_LEN
#define PT_LEN 8
#endif
#ifndef W_SPARSE
#define W_SPARSE 2
#endif
#if (PT_LEN + W_SPARSE * 3) > T
#error "Expected weight (PT_LEN + 3*W_SPARSE) should be <= T (=K/2)."
#endif
#if PT_LEN >= N
#error "PT_LEN must be < N"
#endif

static unsigned short gpoly[K + 1];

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

static vec vsub(vec a, vec b)
{
    vec c = {0};
    for (int i = 0; i < DEG; i++)
        c.x[i] = (unsigned short)((a.x[i] + N - (b.x[i] % N)) % N);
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

static vec vmul_cyc(vec a, vec b)
{
    vec c = {0};
    for (int i = 0; i < N; i++)
    {
        if (a.x[i] == 0)
            continue;
        for (int j = 0; j < N; j++)
        {
            if (b.x[j] == 0)
                continue;
            int idx = (i + j) % N;
            c.x[idx] = (unsigned short)((c.x[idx] + (long long)a.x[i] * b.x[j]) % N);
        }
    }
    return c;
}

static vec vmul_poly(vec a, vec b)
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

/* 定義式によるシンドローム H(v): S[m] = sum_j v[j] * j^m / g(j) mod N */
static void synd_goppa_raw(const unsigned short *v, const unsigned short *g, int t, unsigned short *S)
{
    memset(S, 0, (size_t)t * sizeof *S);
    for (int j = 0; j < N; j++)
    {
        if (!v[j])
            continue;
        long long ga = 0;
        for (int i = t; i >= 0; i--)
            ga = (ga * j + g[i]) % N;
        int inv_ga = ainv((int)ga, N);
        if (inv_ga < 0)
            continue;
        long long w = (long long)v[j] * inv_ga % N;
        long long p = 1;
        for (int m = 0; m < t; m++)
        {
            S[m] = (unsigned short)((S[m] + w * p) % N);
            p = (p * j) % N;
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

    vec om = vtrunc(vmul_poly(syn_raw, lam), K);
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

static vec rand_poly_n(void)
{
    vec p = {0};
    for (int i = 0; i < N; i++)
        p.x[i] = (unsigned short)rnd_range(N);
    return p;
}

/* 末尾 PT_LEN 領域 [N - PT_LEN .. N - 1] を避けて疎ベクトルを生成 */
static vec rand_sparse_prefix(int weight)
{
    vec p = {0};
    int limit = N - PT_LEN;
    if (limit <= 1)
        return p;
    int cnt = 0;
    while (cnt < weight)
    {
        int idx = 1 + rnd_range(limit - 1);
        if (p.x[idx] == 0)
        {
            p.x[idx] = (unsigned short)(1 + rnd_range(N - 1));
            cnt++;
        }
    }
    return p;
}

typedef struct
{
    vec h;
    vec s;
    vec x;
    vec y;
} pke_key;

typedef struct
{
    unsigned short f[K];
    vec u;
} pke_ct;

static void pke_keygen(pke_key *sk)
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

    sk->h = rand_poly_n();
    sk->x = rand_sparse_prefix(W_SPARSE);
    sk->y = rand_sparse_prefix(W_SPARSE);
    sk->s = vadd(sk->x, vmul_cyc(sk->h, sk->y));
}

/* s = x + h*y, v = s*r2 - r1*y + e + m, f = H(v), u = r1 + h*r2, c = (f, u) */
static void pke_encrypt(const pke_key *sk, const unsigned char m[PT_LEN],
                        pke_ct *ct, vec *out_v, vec *out_err_mix)
{
    vec r1 = rand_sparse_prefix(W_SPARSE);
    vec r2 = rand_sparse_prefix(W_SPARSE);
    vec e  = rand_sparse_prefix(W_SPARSE);

    vec m_vec = {0};
    int base = N - PT_LEN;
    for (int i = 0; i < PT_LEN; i++)
        m_vec.x[base + i] = (unsigned short)(m[i] + 1);

    ct->u = vadd(r1, vmul_cyc(sk->h, r2));

    vec sr2 = vmul_cyc(sk->s, r2);
    vec r1y = vmul_cyc(r1, sk->y);
    vec v = vadd(vadd(vsub(sr2, r1y), e), m_vec);

    synd_goppa_raw(v.x, gpoly, K, ct->f);

    if (out_v)
        *out_v = v;
    if (out_err_mix)
        *out_err_mix = vadd(vsub(vmul_cyc(sk->x, r2), r1y), vadd(e, m_vec));
}

/* 復号: f - H(u*y) -> BM -> Chien -> Forney -> 末尾 PT_LEN から m を復元 */
static int pke_decrypt(const pke_key *sk, const pke_ct *ct, unsigned char pt[PT_LEN], vec *out_e_rec)
{
    vec uy = vmul_cyc(ct->u, sk->y);
    unsigned short h_uy[K];
    synd_goppa_raw(uy.x, gpoly, K, h_uy);

    unsigned short raw_arr[K];
    vec raw = {0}, sv = {0};
    for (int i = 0; i < K; i++)
    {
        unsigned short diff = (unsigned short)((ct->f[i] + N - (h_uy[i] % N)) % N);
        raw_arr[i] = diff;
        raw.x[i] = diff;
        sv.x[K - 1 - i] = diff;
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
    if (out_e_rec)
        *out_e_rec = e;

    unsigned short s2[K];
    synd_goppa_raw(e.x, gpoly, K, s2);
    if (memcmp(raw_arr, s2, sizeof(s2)) != 0)
        return 0;

    int base = N - PT_LEN;
    for (int i = 0; i < PT_LEN; i++)
    {
        unsigned short x = e.x[base + i];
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
    int base = N - len;
    printf("%s (nonzero):\n", label);
    for (int i = 0; i < len; i++)
    {
        if (pt[i] != 0)
        {
            printf("  (i=%d, pos=%d: %u [enc=%u])", i, base + i, pt[i], (unsigned)(pt[i] + 1));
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
    const char *msg = (argc > 1) ? argv[1] : "HI!";
    size_t ml = strlen(msg);
    memcpy(pt, msg, ml > PT_LEN ? PT_LEN : ml);

    printf("N=%d K=%d T=%d PT_LEN=%d W_SPARSE=%d\n", N, K, T, PT_LEN, W_SPARSE);
    print_nonzero_pt("[PLAINTEXT]", pt, PT_LEN);

    pke_key sk;
    pke_keygen(&sk);

    pke_ct ct;
    vec v = {0}, err_mix = {0};
    pke_encrypt(&sk, pt, &ct, &v, &err_mix);

    print_nonzero_u16("[VECTOR v]", v.x, N);
    print_nonzero_u16("[ERR_MIX x*r2-r1*y+e+m]", err_mix.x, N);
    print_nonzero_u16("[CIPHERTEXT u]", ct.u.x, N);

    printf("[CIPHERTEXT f[0..%d]]:\n", K - 1);
    for (int i = 0; i < K; i++)
    {
        printf(" %5u", ct.f[i]);
        if ((i + 1) % 8 == 0 || i + 1 == K)
            printf("\n");
    }

    vec e_rec = {0};
    int ok = pke_decrypt(&sk, &ct, dec, &e_rec);
    print_nonzero_u16("[DEC_ERR e_rec]", e_rec.x, N);

    printf("[DEC] %s : \"%.*s\"\n", ok ? "OK" : "FAIL", PT_LEN, dec);
    printf("[CHECK] plaintext match = %d\n", ok && memcmp(pt, dec, PT_LEN) == 0);
    return 0;
}
