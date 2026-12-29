#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <assert.h>

#include "global-p.h"
#include "struct.h"

typedef struct
{
    vec f;
    vec g;
    vec h;
} ymo;

/* 実行時設定 */
typedef struct
{
    int p;          /* 素体（法） P <= N */
    int n_dim;      /* 使用次元（ベクトル長） <= N */
    int k_dim;      /* シンドローム長 / Goppa多項式次数 <= K */
    int t_cap;      /* 訂正限界 floor(k_dim / 2) */
    int pt_len;     /* 平文長（後半領域で順序維持ランダム配置） */
    int w_sparse;   /* 疎ベクトル x, y, r1, r2, e の各重み */
    const char *msg;
} pke_cfg;

static pke_cfg g_cfg;
static unsigned short gpoly[K + 1];

static int is_prime(int x)
{
    if (x < 2)
        return 0;
    if (x == 2)
        return 1;
    if (x % 2 == 0)
        return 0;
    for (int i = 3; (long long)i * i <= x; i += 2)
    {
        if (x % i == 0)
            return 0;
    }
    return 1;
}

static unsigned short pow_mod(int base, int exp, int mod)
{
    long long res = 1;
    long long b = base % mod;
    if (b < 0)
        b += mod;
    for (int i = 0; i < exp; i++)
        res = (res * b) % mod;
    return (unsigned short)res;
}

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
    int mod = g_cfg.p;
    for (int i = 0; i < DEG; i++)
        c.x[i] = (unsigned short)((a.x[i] + b.x[i]) % mod);
    return c;
}

static vec vsub(vec a, vec b)
{
    vec c = {0};
    int mod = g_cfg.p;
    for (int i = 0; i < DEG; i++)
        c.x[i] = (unsigned short)((a.x[i] + mod - (b.x[i] % mod)) % mod);
    return c;
}

static int vis_zero(vec a)
{
    int mod = g_cfg.p;
    for (int i = 0; i < DEG; i++)
    {
        if ((a.x[i] % mod) != 0)
            return 0;
    }
    return 1;
}

static vec vmul_cyc(vec a, vec b)
{
    vec c = {0};
    int len = g_cfg.n_dim;
    int mod = g_cfg.p;
    for (int i = 0; i < len; i++)
    {
        if (a.x[i] == 0)
            continue;
        for (int j = 0; j < len; j++)
        {
            if (b.x[j] == 0)
                continue;
            int idx = (i + j) % len;
            c.x[idx] = (unsigned short)((c.x[idx] + (long long)a.x[i] * b.x[j]) % mod);
        }
    }
    return c;
}

static vec vmul_poly(vec a, vec b)
{
    vec c = {0};
    int mod = g_cfg.p;
    int k = deg(a);
    int l = deg(b);
    for (int i = 0; i <= k; i++)
    {
        for (int j = 0; j <= l; j++)
        {
            if (i + j < DEG)
                c.x[i + j] = (unsigned short)((c.x[i + j] + (long long)a.x[i] * b.x[j]) % mod);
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
    int mod = g_cfg.p;
    int d = deg(f);
    for (int i = 1; i <= d; i++)
        df.x[i - 1] = (unsigned short)(((long long)f.x[i] * i) % mod);
    return df;
}

static vec vtrunc(vec f, int trunc_len)
{
    vec r = {0};
    int mod = g_cfg.p;
    int limit = (DEG < trunc_len) ? DEG : trunc_len;
    for (int i = 0; i < limit; i++)
        r.x[i] = (unsigned short)(f.x[i] % mod);
    return r;
}

static unsigned short veval(vec f, int x_val)
{
    long long acc = 0;
    int mod = g_cfg.p;
    int d = deg(f);
    for (int i = 0; i <= d; i++)
    {
        if (f.x[i] == 0)
            continue;
        acc = (acc + (long long)f.x[i] * pow_mod(x_val, i, mod)) % mod;
    }
    return (unsigned short)(acc % mod);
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
    int mod = g_cfg.p;
    int k = deg(a) + 1;
    int l = deg(b) + 1;
    for (int i = 0; i < k; i++)
    {
        for (int j = 0; j < l; j++)
            if (a.x[i] > 0 && i + j < DEG)
                c.x[i + j] = (unsigned short)((c.x[i + j] + (long long)a.x[i] * b.x[j]) % mod);
    }
    return c;
}

static int bm_itr(unsigned short s[], ymo *out)
{
    vec U1[2][2] = {0}, U2[2][2][2] = {0};
    int mod = g_cfg.p;
    int k_dim = g_cfg.k_dim;
    int t_cap = g_cfg.t_cap;

    U2[0][0][0].x[0] = 1;
    U2[0][1][1].x[0] = 1;

    for (int m = 0; m < k_dim; m++)
    {
        int d = deg(U2[0][0][0]);
        int p = 2 * d - m - 1;
        long long myu = 0;
        for (int i = 0; i <= d; i++)
            myu = (myu + (long long)U2[0][0][0].x[i] * s[i + (m - d)]) % mod;

        memset(U1, 0, sizeof(U1));
        if (myu == 0 || p >= 0)
        {
            U1[0][0].x[0] = 1;
            if (p >= 0 && p < DEG)
                U1[0][1].x[p] = (unsigned short)((mod - (myu % mod)) % mod);
            U1[1][1].x[0] = 1;
        }
        else
        {
            p = -p;
            if (p < DEG)
                U1[0][0].x[p] = 1;
            U1[0][1].x[0] = (unsigned short)((mod - (myu % mod)) % mod);
            int inv_myu = ainv((int)myu, mod);
            U1[1][0].x[0] = (unsigned short)(inv_myu < 0 ? 0 : inv_myu);
        }
        for (int i = 0; i < 2; i++)
            for (int j = 0; j < 2; j++)
                for (int k = 0; k < 2; k++)
                    U2[1][i][j] = vadd(U2[1][i][j], pmul(U1[i][k], U2[0][k][j]));

        memcpy(U2[0], U2[1], sizeof(U2[0]));
        memset(U2[1], 0, sizeof(U2[1]));
    }
    out->f = U2[0][0][0];
    out->g = U2[0][1][0];
    out->h = U2[0][0][1];
    if (deg(out->f) <= t_cap)
        return 1;
    return 0;
}

/* 定義式によるシンドローム H(v): S[m] = sum_j v[j] * j^m / g(j) mod P */
static void synd_goppa_raw(const unsigned short *v, const unsigned short *g, int t, unsigned short *S)
{
    int mod = g_cfg.p;
    int len = g_cfg.n_dim;
    memset(S, 0, (size_t)t * sizeof *S);
    for (int j = 0; j < len; j++)
    {
        if (!v[j])
            continue;
        long long ga = 0;
        for (int i = t; i >= 0; i--)
            ga = (ga * j + g[i]) % mod;
        int inv_ga = ainv((int)ga, mod);
        if (inv_ga < 0)
            continue;
        long long w = (long long)v[j] * inv_ga % mod;
        long long pw = 1;
        for (int m = 0; m < t; m++)
        {
            S[m] = (unsigned short)((S[m] + w * pw) % mod);
            pw = (pw * j) % mod;
        }
    }
}

static vec forney_goppa(vec bmf, vec syn_raw, const int positions[], int cnt)
{
    vec e_est = {0};
    vec lam = bmf;
    int mod = g_cfg.p;
    int k_dim = g_cfg.k_dim;
    int c0 = lam.x[0] % mod;
    int ic = ainv(c0, mod);
    if (c0 == 0 || ic < 0)
        return e_est;

    for (int i = 0; i < DEG; i++)
        lam.x[i] = (unsigned short)(((long long)lam.x[i] * ic) % mod);

    vec om = vtrunc(vmul_poly(syn_raw, lam), k_dim);
    vec dl = vderiv(lam);

    for (int k = 0; k < cnt; k++)
    {
        int a = positions[k];
        if (a == 0)
            continue;
        int ia = ainv(a, mod);
        long long num = veval(om, ia);
        long long den = veval(dl, ia);
        long long wk = mat[a][0] % mod;
        int inv_den = ainv((int)den, mod);
        int inv_wk = ainv((int)wk, mod);
        if (den == 0 || wk == 0 || inv_den < 0 || inv_wk < 0)
            continue;

        long long val = num * inv_den % mod;
        val = val * inv_wk % mod;
        val = val * a % mod;
        val = (mod - val) % mod;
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

/* [lo, hi) から重複なし count 個を選び、昇順ソートして out_pos に格納 */
static int pick_sorted_positions(int lo, int hi, int count, int *out_pos)
{
    int span = hi - lo;
    if (count < 0 || count > span)
        return 0;
    if (count == 0)
        return 1;

    int *pool = (int *)malloc((size_t)span * sizeof(int));
    if (!pool)
        return 0;
    for (int i = 0; i < span; i++)
        pool[i] = lo + i;

    for (int i = 0; i < count; i++)
    {
        int j = i + rnd_range(span - i);
        int tmp = pool[i];
        pool[i] = pool[j];
        pool[j] = tmp;
        out_pos[i] = pool[i];
    }
    free(pool);

    for (int i = 0; i < count; i++)
    {
        for (int j = i + 1; j < count; j++)
        {
            if (out_pos[j] < out_pos[i])
            {
                int tmp = out_pos[i];
                out_pos[i] = out_pos[j];
                out_pos[j] = tmp;
            }
        }
    }
    return 1;
}

/* [lo, hi) の範囲内に疎ベクトルを生成（位置0はロケータ除外のため避ける） */
static vec rand_sparse_range(int lo, int hi, int weight)
{
    vec p = {0};
    int mod = g_cfg.p;
    if (lo < 1)
        lo = 1;
    int span = hi - lo;
    if (span <= 0 || weight <= 0)
        return p;
    if (weight > span)
        weight = span;

    int *pos = (int *)malloc((size_t)weight * sizeof(int));
    if (!pos || !pick_sorted_positions(lo, hi, weight, pos))
    {
        free(pos);
        return p;
    }
    for (int i = 0; i < weight; i++)
        p.x[pos[i]] = (unsigned short)(1 + rnd_range(mod - 1));
    free(pos);
    return p;
}

/* 後半領域 [split, n_dim) をゼロにして前半のみ残す */
static vec rand_poly_n(void)
{
    vec p = {0};
    int len = g_cfg.n_dim;
    int mod = g_cfg.p;
    for (int i = 0; i < len; i++)
        p.x[i] = (unsigned short)rnd_range(mod);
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
    int m_pos[N];
    int m_count;
} pke_ct;

static void pke_keygen(pke_key *sk)
{
    int mod = g_cfg.p;
    int len = g_cfg.n_dim;
    int k_dim = g_cfg.k_dim;
    int w = g_cfg.w_sparse;
    int split = len - g_cfg.pt_len;
    /* 積 x*r2, y*r1 が巡回折返しせず平文領域より前に収まる範囲 */
    int sparse_hi = (split + 1) / 2;
    if (sparse_hi < 2)
        sparse_hi = 2;

    for (;;)
    {
        for (int i = 0; i < k_dim; i++)
            gpoly[i] = (unsigned short)rnd_range(mod);
        gpoly[k_dim] = 1;

        int ok = 1;
        for (int a = 0; a < len && ok; a++)
        {
            long long acc = 0;
            for (int i = k_dim; i >= 0; i--)
                acc = (acc * a + gpoly[i]) % mod;
            if (acc == 0)
                ok = 0;
        }
        if (ok)
            break;
    }
    for (int a = 0; a < len; a++)
    {
        long long acc = 0;
        for (int i = k_dim; i >= 0; i--)
            acc = (acc * a + gpoly[i]) % mod;
        int inv = ainv((int)acc, mod);
        mat[a][0] = (unsigned short)(inv < 0 ? 0 : inv);
    }

    sk->h = rand_poly_n();
    sk->x = rand_sparse_range(1, sparse_hi, w);
    sk->y = rand_sparse_range(1, sparse_hi, w);
    sk->s = vadd(sk->x, vmul_cyc(sk->h, sk->y));
}

/* x*r2-y*r1+e の次数を split 未満に制限し、平文領域と分離する */
static int pke_encrypt(const pke_key *sk, const unsigned char *m,
                       pke_ct *ct, vec *out_v, vec *out_err_mix)
{
    int w = g_cfg.w_sparse;
    int len = g_cfg.n_dim;
    int pt_len = g_cfg.pt_len;
    int split = len - pt_len;
    /* 積の最大次数を平文領域の開始位置より小さくする */
    int sparse_hi = (split + 1) / 2;
    if (sparse_hi < 2)
        sparse_hi = 2;

    int msg_len = (int)strlen(g_cfg.msg);
    if (msg_len > pt_len)
        msg_len = pt_len;
    if (!pick_sorted_positions(split, len, msg_len, ct->m_pos))
        return 0;
    ct->m_count = msg_len;

    vec r1 = rand_sparse_range(1, sparse_hi, w);
    vec r2 = rand_sparse_range(1, sparse_hi, w);
    vec e  = rand_sparse_range(1, sparse_hi, w);

    vec m_vec = {0};
    for (int i = 0; i < msg_len; i++)
        m_vec.x[ct->m_pos[i]] = (unsigned short)(m[i] + 1);

    ct->u = vadd(r1, vmul_cyc(sk->h, r2));

    /* v = s*r2 + e + m。復号側で u*y を引くと
       x*r2 - y*r1 + e + m が得られる。 */
    vec sr2 = vmul_cyc(sk->s, r2);
    vec v = vadd(vadd(sr2, e), m_vec);

    /* u*y を差し引いた後に残る前半の誤り成分 */
    vec xr2 = vmul_cyc(sk->x, r2);
    vec yr1 = vmul_cyc(sk->y, r1);
    vec err_only = vadd(vsub(xr2, yr1), e);

    synd_goppa_raw(v.x, gpoly, g_cfg.k_dim, ct->f);

    if (out_v)
        *out_v = v;
    if (out_err_mix)
        *out_err_mix = err_only;
    return 1;
}

static int pke_decrypt(const pke_key *sk, const pke_ct *ct, unsigned char *pt, vec *out_e_rec)
{
    int mod = g_cfg.p;
    int len = g_cfg.n_dim;
    int k_dim = g_cfg.k_dim;
    int pt_len = g_cfg.pt_len;
    int msg_len = (int)strlen(g_cfg.msg);
    if (msg_len > pt_len)
        msg_len = pt_len;

    if (ct->m_count != msg_len)
        return 0;

    vec uy = vmul_cyc(ct->u, sk->y);
    unsigned short h_uy[K];
    synd_goppa_raw(uy.x, gpoly, k_dim, h_uy);

    unsigned short raw_arr[K];
    vec raw = {0}, sv = {0};
    for (int i = 0; i < k_dim; i++)
    {
        unsigned short diff = (unsigned short)((ct->f[i] + mod - (h_uy[i] % mod)) % mod);
        raw_arr[i] = diff;
        raw.x[i] = diff;
        sv.x[k_dim - 1 - i] = diff;
    }
    if (vis_zero(raw))
        return 0;

    ymo bm;
    if (!bm_itr(sv.x, &bm))
        return 0;

    vec lambda = vrev(bm.f);
    int positions[N], cnt = 0;
    for (int i = 0; i < len; i++)
        if (veval(lambda, i) == 0)
            positions[cnt++] = i;
    if (cnt != deg(bm.f))
        return 0;

    vec e = forney_goppa(bm.f, raw, positions, cnt);
    if (out_e_rec)
        *out_e_rec = e;

    unsigned short s2[K];
    synd_goppa_raw(e.x, gpoly, k_dim, s2);
    if (memcmp(raw_arr, s2, (size_t)k_dim * sizeof(unsigned short)) != 0)
        return 0;

    for (int i = 0; i < msg_len; i++)
    {
        int pos = ct->m_pos[i];
        if (pos < 0 || pos >= len)
            return 0;
        unsigned short x = e.x[pos];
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

static void print_nonzero_pt(const char *label, const pke_ct *ct, const unsigned char *pt, int msg_len)
{
    printf("%s (order-preserved random positions):\n", label);
    for (int i = 0; i < msg_len; i++)
    {
        printf("  (i=%d, pos=%d: %u [enc=%u])", i, ct->m_pos[i], pt[i], (unsigned)(pt[i] + 1));
        if ((i + 1) % 4 == 0 || i + 1 == msg_len)
            printf("\n");
    }
    printf("  -> message symbols = %d / reserved region = %d\n", msg_len, g_cfg.pt_len);
}

static void print_help(const char *prog)
{
    printf("Usage: %s [options] [message]\n", prog);
    printf("Options:\n");
    printf("  -p <prime>   素体（法） P を指定 (default: %d, 範囲: 257 <= P <= %d, 素数)\n", N, N);
    printf("  -n <dim>     使用次元（ベクトル長）を指定 (default: %d, 範囲: 4 <= n <= %d)\n", N, N);
    printf("  -k <len>     シンドローム長 K を指定 (default: %d, 範囲: 2 <= k <= %d)\n", K, K);
    printf("  -m <len>     メッセージ長 PT_LEN を指定 (default: 8, 範囲: 1 <= m < n)\n");
    printf("  -w <weight>  疎ベクトル重み W_SPARSE を指定 (default: 2, 範囲: 0 <= w)\n");
    printf("  -h, --help   このヘルプを表示\n");
    printf("Note: global-p.h の N=%d, K=%d がコンパイル時の上限です。\n", N, K);
}

static int parse_int_arg(const char *opt, const char *val, int *out)
{
    char *end = NULL;
    long v = strtol(val, &end, 10);
    if (!val || *val == '\0' || (end && *end != '\0'))
    {
        fprintf(stderr, "Error: %s の値が整数ではありません: %s\n", opt, val ? val : "(null)");
        return 0;
    }
    *out = (int)v;
    return 1;
}

int main(int argc, char **argv)
{
    g_cfg.p = N;
    g_cfg.n_dim = N;
    g_cfg.k_dim = K;
    g_cfg.pt_len = 8;
    g_cfg.w_sparse = 2;
    g_cfg.msg = "HI!";

    for (int i = 1; i < argc; i++)
    {
        if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0)
        {
            print_help(argv[0]);
            return 0;
        }
        else if (strcmp(argv[i], "-p") == 0 && i + 1 < argc)
        {
            if (!parse_int_arg("-p", argv[++i], &g_cfg.p))
                return 1;
        }
        else if (strcmp(argv[i], "-n") == 0 && i + 1 < argc)
        {
            if (!parse_int_arg("-n", argv[++i], &g_cfg.n_dim))
                return 1;
        }
        else if (strcmp(argv[i], "-k") == 0 && i + 1 < argc)
        {
            if (!parse_int_arg("-k", argv[++i], &g_cfg.k_dim))
                return 1;
        }
        else if (strcmp(argv[i], "-m") == 0 && i + 1 < argc)
        {
            if (!parse_int_arg("-m", argv[++i], &g_cfg.pt_len))
                return 1;
        }
        else if (strcmp(argv[i], "-w") == 0 && i + 1 < argc)
        {
            if (!parse_int_arg("-w", argv[++i], &g_cfg.w_sparse))
                return 1;
        }
        else if (argv[i][0] == '-')
        {
            fprintf(stderr, "Error: 不明なオプションまたは引数不足: %s\n", argv[i]);
            print_help(argv[0]);
            return 1;
        }
        else
        {
            g_cfg.msg = argv[i];
        }
    }

    if (!is_prime(g_cfg.p) || g_cfg.p < 257 || g_cfg.p > N)
    {
        fprintf(stderr, "Error: -p は 257 以上 %d 以下の素数にしてください (指定値: %d)\n", N, g_cfg.p);
        return 1;
    }
    if (g_cfg.n_dim < 4 || g_cfg.n_dim > N || g_cfg.n_dim > g_cfg.p)
    {
        fprintf(stderr, "Error: -n は 4 以上 min(%d, P=%d) 以下にしてください (指定値: %d)\n", N, g_cfg.p, g_cfg.n_dim);
        return 1;
    }
    if (g_cfg.k_dim < 2 || g_cfg.k_dim > K)
    {
        fprintf(stderr, "Error: -k は 2 以上 %d 以下にしてください (指定値: %d)\n", K, g_cfg.k_dim);
        return 1;
    }
    if (g_cfg.pt_len < 1 || g_cfg.pt_len >= g_cfg.n_dim)
    {
        fprintf(stderr, "Error: -m は 1 以上 n-1(%d) 以下にしてください (指定値: %d)\n", g_cfg.n_dim - 1, g_cfg.pt_len);
        return 1;
    }
    if (g_cfg.w_sparse < 0)
    {
        fprintf(stderr, "Error: -w は 0 以上にしてください (指定値: %d)\n", g_cfg.w_sparse);
        return 1;
    }
    {
        int split = g_cfg.n_dim - g_cfg.pt_len;
        int sparse_hi = (split + 1) / 2;
        if (sparse_hi < 2)
            sparse_hi = 2;
        if (g_cfg.w_sparse > sparse_hi - 1)
        {
            fprintf(stderr,
                    "Error: -w=%d が大きすぎます。この設定で選べる最大重みは %d です\n",
                    g_cfg.w_sparse, sparse_hi - 1);
            return 1;
        }
    }

    g_cfg.t_cap = g_cfg.k_dim / 2;

    srand(rnd32());

    size_t msg_len = strlen(g_cfg.msg);
    if (msg_len > (size_t)g_cfg.pt_len)
    {
        fprintf(stderr, "Error: メッセージ長 %zu が -m の後半予約領域 %d を超えています\n",
                msg_len, g_cfg.pt_len);
        return 1;
    }
    unsigned char *pt = (unsigned char *)calloc(msg_len ? msg_len : 1, 1);
    unsigned char *dec = (unsigned char *)calloc(msg_len ? msg_len : 1, 1);
    if (!pt || !dec)
    {
        fprintf(stderr, "Error: メモリ確保に失敗しました\n");
        free(pt);
        free(dec);
        return 1;
    }

    memcpy(pt, g_cfg.msg, msg_len);

    printf("P=%d n=%d K=%d T=%d RESERVED_TAIL=%d W_SPARSE=%d\n",
           g_cfg.p, g_cfg.n_dim, g_cfg.k_dim, g_cfg.t_cap, g_cfg.pt_len, g_cfg.w_sparse);
    printf("MESSAGE_LEN=%zu (randomly placed within [%d,%d))\n",
           msg_len, g_cfg.n_dim - g_cfg.pt_len, g_cfg.n_dim);
    {
        long long worst_support = 2LL * g_cfg.w_sparse * g_cfg.w_sparse
                                + g_cfg.w_sparse + (long long)msg_len;
        if (worst_support > g_cfg.t_cap)
            printf("[WARN] 推定最大誤り数 %lld > T (%d)。訂正限界を超える可能性があります\n",
                   worst_support, g_cfg.t_cap);
    }

    pke_key sk;
    pke_keygen(&sk);

    pke_ct ct;
    vec v = {0}, err_mix = {0};
    if (!pke_encrypt(&sk, pt, &ct, &v, &err_mix))
    {
        fprintf(stderr, "Error: 暗号化に失敗しました\n");
        free(pt);
        free(dec);
        return 1;
    }

    print_nonzero_pt("[PLAINTEXT]", &ct, pt, (int)msg_len);
    print_nonzero_u16("[VECTOR v = s*r2+e+m]", v.x, g_cfg.n_dim);
    print_nonzero_u16("[ERROR_ONLY x*r2-y*r1+e]", err_mix.x, g_cfg.n_dim);
    print_nonzero_u16("[CIPHERTEXT u]", ct.u.x, g_cfg.n_dim);

    printf("[CIPHERTEXT f[0..%d]]:\n", g_cfg.k_dim - 1);
    for (int i = 0; i < g_cfg.k_dim; i++)
    {
        printf(" %5u", ct.f[i]);
        if ((i + 1) % 8 == 0 || i + 1 == g_cfg.k_dim)
            printf("\n");
    }

    vec e_rec = {0};
    int ok = pke_decrypt(&sk, &ct, dec, &e_rec);
    print_nonzero_u16("[DEC_ERR e_rec]", e_rec.x, g_cfg.n_dim);

    printf("[DEC] %s : \"%.*s\"\n", ok ? "OK" : "FAIL", (int)msg_len, dec);
    printf("[CHECK] plaintext match = %d\n", ok && memcmp(pt, dec, msg_len) == 0);

    free(pt);
    free(dec);
    return 0;
}