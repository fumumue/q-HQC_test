#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <assert.h>

#include "global-p.h"
#include "struct.h"
#include "chash-p.c"

#define SEPARABLE 0

typedef struct
{
    int prime;      /* 素体 (法) <= N */
    int dim;        /* 次元 (使用長) <= N */
    int k_deg;      /* 多項式次数 / シンドローム長 <= K */
    int t_cap;      /* 訂正限界 */
    int pt_len;     /* メッセージ長 */
    int err_wt;     /* エラーの重み (ランダム誤り数) */
    const char *msg;
} pke_opt;

static pke_opt g_opt = {
    .prime  = N,
    .dim    = N,
    .k_deg  = K,
    .t_cap  = T,
    .pt_len = 64,
    .err_wt = 64,
    .msg    = "Hello, Niederreiter PKE!"
};

unsigned short g[K + 1] = {0};

static int is_prime_int(int x)
{
    if (x < 2)
        return 0;
    if (x == 2)
        return 1;
    if (x % 2 == 0)
        return 0;
    for (int d = 3; (long long)d * d <= x; d += 2)
    {
        if (x % d == 0)
            return 0;
    }
    return 1;
}

static unsigned short pow_mod_u16(int base, int exp, int mod)
{
    long long res = 1;
    long long b = base % mod;
    if (b < 0)
        b += mod;
    for (int i = 0; i < exp; i++)
        res = (res * b) % mod;
    return (unsigned short)res;
}

// ランダム多項式の生成
static void
ginit(void)
{
    int j, count = 0, k = 0;
    unsigned short gg[K + 1] = {0};
    int k_deg = g_opt.k_deg;
    int mod = g_opt.prime;

    printf("in ginit\n");

    g[k_deg] = 1;
    g[0] = (unsigned short)(rand() % mod);
    k = (k_deg > 1) ? (rand() % (k_deg - 1)) : 0;
    if (k > 0)
    {
        while (count < k)
        {
            printf("in whule\n");
            j = rand() % k_deg;
            if (j < k_deg && j > 0 && g[j] == 0)
            {
                g[j] = (unsigned short)(rand() % mod);
                count++;
            }
        }
    }

    for (j = 0; j < k_deg + 1; j++)
        gg[j] = g[k_deg - j];

    memcpy(g, gg, (size_t)(k_deg + 1) * sizeof(unsigned short));
}

// OP型からベクトル型への変換
vec o2v(OP f)
{
    vec a = {0};
    int i;

    for (i = 0; i < K * E; i++)
    {
        if (f.t[i].a > 0 && f.t[i].n < K * E)
            a.x[f.t[i].n] = f.t[i].a;
    }

    return a;
}

// ベクトル型からOP型への変換
OP v2o(vec a)
{
    int i, j = 0;
    OP f = {0};

    for (i = 0; i < K * E; i++)
    {
        if (a.x[i] > 0)
        {
            f.t[j].n = i;
            f.t[j++].a = a.x[i];
        }
    }

    return f;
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

// 多項式の次数(default)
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

// 多項式を表示する(default)
void printpol(vec a)
{
    int i, n;

    n = deg(a);

    for (i = n; i > -1; i--)
    {
        if (a.x[i] > 0)
        {
            printf("%u*", a.x[i]);
            printf("x^%d", i);
            printf("+");
        }
    }
}

vec kof2(unsigned short c, vec f)
{
    int i, k;
    vec b = {0}, h = {0};
    int mod = g_opt.prime;

    printf("c=%d\n", c);
    b = f;
    k = deg(b);
    printpol(b);
    printf(" =b debugi\n");
    for (i = 0; i < k + 1; i++)
    {
        h.x[i] = (unsigned short)((c * b.x[i]) % mod);
    }
    printpol(h);
    printf(" =h in kof2\n");
    return h;
}

vec vadd(vec a, vec b)
{
    int i;
    vec c = {0};
    int mod = g_opt.prime;

    for (i = 0; i < DEG; i++)
        c.x[i] = (unsigned short)((a.x[i] + b.x[i]) % mod);

    return c;
}

/* 法 P 上の多項式減算 (a - b) mod P */
vec vsub(vec a, vec b)
{
    int i;
    vec c = {0};
    int mod = g_opt.prime;

    for (i = 0; i < DEG; i++)
        c.x[i] = (unsigned short)((a.x[i] + mod - (b.x[i] % mod)) % mod);

    return c;
}

/* 全係数が一致するか判定 */
int veq(vec a, vec b)
{
    int mod = g_opt.prime;
    for (int i = 0; i < DEG; i++)
    {
        if ((a.x[i] % mod) != (b.x[i] % mod))
            return 0;
    }
    return 1;
}

/* ゼロ多項式判定 */
int vis_zero(vec a)
{
    int mod = g_opt.prime;
    for (int i = 0; i < DEG; i++)
    {
        if ((a.x[i] % mod) != 0)
            return 0;
    }
    return 1;
}

/* ハミング重み */
int vweight(vec a)
{
    int w = 0;
    int mod = g_opt.prime;
    for (int i = 0; i < DEG; i++)
    {
        if ((a.x[i] % mod) != 0)
            w++;
    }
    return w;
}

int mul = 0, mul2 = 0;
vec vmul(vec a, vec b)
{
    int i, j, k, l;
    vec c = {0};
    int mod = g_opt.prime;
    if (deg(a) > 128 && deg(b) > 128)
        mul++;
    mul2++;

    k = deg(a);
    l = deg(b);

    for (i = 0; i < k + 1; i++)
    {
        for (j = 0; j < l + 1; j++)
        {
            if (i + j < DEG)
            {
                c.x[i + j] = (unsigned short)((c.x[i + j] + (long long)a.x[i] * b.x[j]) % mod);
            }
        }
    }

    return c;
}

/* 巡回畳み込み (a * b) mod (X^dim - 1), 係数は mod P */
vec vmul_cyc(vec a, vec b)
{
    vec c = {0};
    int k = deg(a);
    int l = deg(b);
    int mod = g_opt.prime;
    int dim = g_opt.dim;

    for (int i = 0; i <= k; i++)
    {
        if (a.x[i] == 0)
            continue;
        for (int j = 0; j <= l; j++)
        {
            if (b.x[j] == 0)
                continue;
            int idx = (i + j) % dim;
            c.x[idx] = (unsigned short)((c.x[idx] + (long long)a.x[i] * b.x[j]) % mod);
        }
    }
    return c;
}

unsigned short vb[K * 2][N] = {0};
unsigned short gt[K * 2][K * 2] = {0};

void van(int kk)
{
    int i, j;
    int dim = g_opt.dim;
    int mod = g_opt.prime;

    printf("van der\n");

    for (i = 0; i < dim; i++)
    {
        mat[i][0] = vb[0][i] = 1;
        printf("%d,", vb[0][i]);
    }
    printf("\n");

    for (i = 1; i < kk; i++)
    {
        for (j = 0; j < dim; j++)
        {
            vb[i][j] = pow_mod_u16(j, i, mod);
            printf("g%d,", vb[i][j]);
            mat[j][i] = vb[i][j];
        }
        printf("\n");
    }
}

void ogt(unsigned short pp[], int kk)
{
    int i, j;

    for (i = 0; i < kk; i++)
    {
        for (j = 0; j < kk - i; j++)
        {
            gt[i][j + i] = pp[j];
        }
    }
    for (i = 0; i < kk; i++)
    {
        for (j = 0; j < kk; j++)
            printf("h%d,", gt[i][j]);
        printf("\n");
    }
}

// 配列の値を係数として多項式に設定する
OP setpol(unsigned short f[], int n)
{
    OP g_op;
    vec v = {0};
    int i;

    for (i = 0; i < n; i++)
    {
        v.x[n - 1 - i] = f[i];
    }

    g_op = v2o(v);

    return g_op;
}

OP mkpol()
{
    int i, j, k, flg, ii = 0;
    OP w = {0};
    int k_deg = g_opt.k_deg;

    do
    {
        j = 0;
        k = 0;
        flg = 0;
        memset(g, 0, sizeof(g));
        memset(w.t, 0, sizeof(w));
        ginit();
        ii++;
        if (ii > 100)
        {
            printf("erro=%d\n", ii);
            exit(1);
        }

        for (i = 0; i < k_deg; i++)
        {
            if (g[k_deg - 1] > 0)
                flg = 1;
            if (i % 2 == 1 && g[i] > 0 && i < k_deg)
                k++;
        }

        if ((k > 0 && flg == 0) || (k > 1 && flg == 1))
        {
            w = setpol(g, k_deg + 1);
            j = 1;
        }
    } while (j == 0);

    printpol(o2v(w));
    printf(" ==g\n");

    return w;
}

unsigned short v2a(oterm a)
{
    int j;

    if (a.a == 0)
        return 0;

    for (j = 0; j < M; j++)
    {
        if (j == a.a && a.a > 0)
            return (unsigned short)(j - 1);
    }
    return 0;
}

void printsage(vec a)
{
    int i, j;
    oterm b;

    printf("poly=");
    for (i = 0; i < DEG; i++)
    {
        if (a.x[i] > 0)
        {
            b.a = a.x[i];
            b.n = i;
            j = v2a(b);
            printf("B('a^%d')*X**%d+", j, i);
        }
    }
}

// 多項式の代入値
unsigned short trace(OP f, unsigned short x)
{
    unsigned short u = 0;
    vec v = o2v(f);
    int d = deg(v) + 1;
    int mod = g_opt.prime;

    for (int i = 0; i < d; i++)
    {
        if (v.x[i] > 0)
            u = (unsigned short)((u + (long long)v.x[i] * pow_mod_u16(x, i, mod)) % mod);
    }

    return u;
}

// リーディグタームを抽出(default)
oterm vLT(vec f)
{
    int i;
    oterm t = {0};

    for (i = 0; i < DEG; i++)
    {
        if (f.x[i] > 0)
        {
            t.n = i;
            t.a = f.x[i];
        }
    }

    return t;
}

// aに何をかけたらbになるか
unsigned short equ(unsigned short a, unsigned short b)
{
    return (unsigned short)(oinv(a, (unsigned short)g_opt.prime) * b);
}

// 多項式を単行式で割る
oterm vLTdiv(vec f, oterm t)
{
    oterm tt = {0}, s = {0};
    unsigned short mod = (unsigned short)g_opt.prime;

    tt = vLT(f);
    if (tt.n < t.n)
    {
        s.n = 0;
        s.a = 0;
    }
    else if (tt.n == t.n)
    {
        s.n = 0;
        s.a = equ(t.a, tt.a);
    }
    else if (tt.n > t.n)
    {
        s.n = tt.n - t.n;
        s.a = equ(t.a, tt.a);
    }
    else if (t.n == 0 && t.a > 0)
    {
        s.a = (unsigned short)((tt.a * oinv(t.a, mod)) % mod);
        s.n = tt.n;
    }

    return s;
}

// 多項式を項ずつ掛ける
vec vterml(vec f, oterm t)
{
    int i;
    vec h = {0};
    int mod = g_opt.prime;

    for (i = 0; i < DEG; i++)
    {
        if (f.x[i] > 0 && i + t.n < DEG)
            h.x[i + t.n] = (unsigned short)((f.x[i] * t.a) % mod);
    }

    return h;
}

int vm = 0;
// 多項式の剰余を取る
vec vmod(vec f, vec g_vec)
{
    vec h = {0};
    oterm b = {0}, c = {0};

    vm++;
    if (vLT(f).n < vLT(g_vec).n)
        return f;

    b = vLT(g_vec);

    while (1)
    {
        c = vLTdiv(f, b);
        h = vterml(g_vec, c);
        f = vadd(f, h);
        if (deg(f) == 0 || deg(g_vec) == 0)
            break;
        if (c.n == 0)
            break;
    }
    return f;
}

vec vmul_2(vec a, vec b)
{
    int i, j, k, l;
    vec c = {0};
    int mod = g_opt.prime;
    if (deg(a) > 128 && deg(b) > 128)
        mul++;
    mul2++;

    k = deg(a);
    l = deg(b);

    for (i = 0; i < k + 1; i++)
    {
        for (j = 0; j < l + 1; j++)
        {
            if (i + j < DEG)
            {
                c.x[i + j] = (unsigned short)((c.x[i + j] + (long long)a.x[i] * b.x[j]) % mod);
            }
        }
    }

    return c;
}

int cnty = 0;
vec vpp(vec f, vec mod_vec)
{
    int i;
    vec s = f;

    for (i = 1; i < E + 1; i++)
        s = vmod(vmul_2(s, s), mod_vec);

    return s;
}

// gcd
vec vgcd(vec xx, vec yy)
{
    vec tt = {0}, tmp, h = {0};

    h.x[0] = 1;
    if (deg(xx) < deg(yy))
    {
        tmp = xx;
        xx = yy;
        yy = tmp;
    }
    tt = vmod(xx, yy);
    while (deg(tt) > 0)
    {
        xx = yy;
        yy = tt;
        if (deg(yy) > 0)
            tt = vmod(xx, yy);
        if (vLT(tt).a == 0)
            return yy;
    }
    if (vLT(tt).a == 0)
        return yy;
    return h;
}

vec renritu(MTX a)
{
    unsigned short p, d;
    int i, j, k;
    vec v = {0};
    int k_deg = g_opt.k_deg;
    int dim = g_opt.dim;
    unsigned short mod = (unsigned short)g_opt.prime;

    for (i = 0; i < k_deg; i++)
    {
        p = a.x[i][i];

        for (j = 0; j < (k_deg + 1); j++)
            a.x[i][j] = (unsigned short)((a.x[i][j] * oinv(p, mod)) % mod);

        for (j = 0; j < k_deg; j++)
        {
            if (i != j)
            {
                d = a.x[j][i];
                for (k = i; k < (k_deg + 1); k++)
                    a.x[j][k] = (unsigned short)((a.x[j][k] + d * a.x[i][k]) % mod);
            }
        }
    }
    vec x = {0};
    for (i = 0; i < k_deg; i++)
    {
        v.x[i] = a.x[i][k_deg];
        x.x[i + 1] = v.x[i];
    }
    x.x[0] = 1;

    OP pol = setpol(x.x, k_deg + 1);
    printpol(o2v(pol));
    printf(" ==key\n");
    for (i = 0; i < dim; i++)
    {
        if (trace(pol, (unsigned short)i) % mod == 0)
            printf("uz%d i=%d\n", i, i);
    }
    return v;
}

vec sol(MTX a)
{
    unsigned int p, d;
    int i, j, k;
    int k_deg = g_opt.k_deg;
    int dim = g_opt.dim;
    int mod = g_opt.prime;

    for (i = 0; i < k_deg / 2; i++)
    {
        p = (unsigned int)a.x[i][i];

        for (j = 0; j < (k_deg / 2 + 1); j++)
            a.x[i][j] = (short)((a.x[i][j] * oinv((unsigned short)p, (unsigned short)mod)) % mod);

        for (j = 0; j < k_deg / 2; j++)
        {
            if (i != j)
            {
                d = (unsigned int)a.x[j][i];
                for (k = i; k < (k_deg / 2 + 1); k++)
                {
                    unsigned int rhs = (d * (unsigned int)a.x[i][k]) % mod;
                    if ((unsigned int)a.x[j][k] > rhs)
                        a.x[j][k] = (short)((unsigned int)a.x[j][k] - rhs);
                    else
                        a.x[j][k] = (short)((mod + ((int)a.x[j][k] - (int)rhs)) % mod);
                }
            }
        }
    }
    vec x = {0};
    for (i = 0; i < k_deg / 2; i++)
    {
        if (mod > a.x[i][k_deg / 2])
            x.x[k_deg / 2 - i] = (unsigned short)((mod - a.x[i][k_deg / 2]) % mod);
        else
            x.x[k_deg / 2 - i] = (unsigned short)(a.x[i][k_deg / 2] % mod);
    }
    x.x[0] = 1;

    vec vv = {0};
    OP pol = setpol(x.x, k_deg / 2 + 1);
    for (i = 0; i < dim; i++)
    {
        if (trace(pol, (unsigned short)i) % mod == 0)
            vv.x[i] = 1;
    }
    return vv;
}

vec sol_var(MTX a)
{
    unsigned int p, d;
    int i, j, k;
    vec v = {0};
    int k_deg = g_opt.k_deg;
    int dim = g_opt.dim;
    int mod = g_opt.prime;

    for (i = 0; i < k_deg / 2; i++)
    {
        p = (unsigned int)a.x[i][i];

        for (j = 0; j < (k_deg / 2 + 1); j++)
            a.x[i][j] = (short)((a.x[i][j] * oinv((unsigned short)p, (unsigned short)mod)) % mod);

        for (j = 0; j < k_deg / 2; j++)
        {
            if (i != j)
            {
                d = (unsigned int)a.x[j][i];
                for (k = i; k < (k_deg / 2 + 1); k++)
                {
                    if ((unsigned int)a.x[j][k] > (d * (unsigned int)a.x[i][k]) % mod)
                        a.x[j][k] = (short)((unsigned int)a.x[j][k] - (d * (unsigned int)a.x[i][k]) % mod);
                    else
                        a.x[j][k] = (short)((mod + ((int)a.x[j][k] - (int)((d * a.x[i][k]) % mod))) % mod);
                }
            }
        }
    }
    vec x = {0};
    for (i = 0; i < k_deg / 2; i++)
    {
        if (mod > a.x[i][k_deg / 2])
            x.x[k_deg / 2 - i] = (unsigned short)((mod - a.x[i][k_deg / 2]) % mod);
        else
            x.x[k_deg / 2 - i] = (unsigned short)(a.x[i][k_deg / 2] % mod);
    }
    x.x[0] = 1;

    vec vv = {0};
    OP pol = setpol(x.x, k_deg / 2 + 1);
    for (i = 0; i < dim; i++)
    {
        if (trace(pol, (unsigned short)i) % mod == 0)
            vv.x[i] = 1;
    }
    return vv;
}

vec mkd(OP w, int kk)
{
    unsigned short tr[N] = {0};
    unsigned short ta[N] = {0};
    vec r = {0};
    int dim = g_opt.dim;
    int k_deg = g_opt.k_deg;
    unsigned short mod = (unsigned short)g_opt.prime;

aa:
    memset(mat, 0, sizeof(mat));
    w = mkpol();
    r = o2v(w);
    memset(ta, 0, sizeof(ta));

    for (int i = 0; i < dim; i++)
    {
        ta[i] = trace(w, (unsigned short)i);
        if (ta[i] == 0)
            goto aa;
    }
    for (int i = 0; i < dim; i++)
        tr[i] = oinv(ta[i], mod);
    memset(g, 0, sizeof(g));

    van(kk);
    ogt(r.x, kk);

    for (int i = 0; i < M && i < dim; i++)
    {
        for (int j = 0; j < k_deg; j++)
            mat[i][j] = (unsigned short)((vb[j][i] * tr[i]) % mod);
    }
    return o2v(w);
}

void vv(int kk)
{
    int i, j;
    OP r = mkpol();
    unsigned short tr[N];
    unsigned short ta[N] = {0};
    int dim = g_opt.dim;
    unsigned short mod = (unsigned short)g_opt.prime;

    printf("van der\n");
    van(g_opt.k_deg);

aa:
    r = mkpol();

    for (i = 0; i < dim; i++)
    {
        ta[i] = trace(r, (unsigned short)i);
        if (ta[i] == 0)
        {
            printf("trace 0 @ %d\n", i);
            goto aa;
        }
    }

    for (i = 0; i < dim; i++)
        tr[i] = oinv(ta[i], mod);

    for (i = 0; i < dim; i++)
    {
        for (j = 0; j < kk; j++)
            mat[i][j] = (unsigned short)((vb[j][i] * tr[i]) % mod);
    }
    for (i = 0; i < g_opt.k_deg; i++)
    {
        for (j = 0; j < dim; j++)
            printf("c%d,", mat[j][i]);
        printf("\n");
    }
}

void mkerr(unsigned short *z1, int num)
{
    int j = 0, l;
    int dim = g_opt.dim;

    memset(z1, 0, sizeof(unsigned short) * (size_t)dim);

    while (j < num)
    {
        l = rand() % (dim - 1);
        if (0 == z1[l] && l > 0)
        {
            z1[l] = 1;
            j++;
        }
    }
}

OP synd(unsigned short zz[], int kk)
{
    unsigned short syn[K] = {0}, s = 0;
    int i, j;
    OP f_op = {0};
    int dim = g_opt.dim;
    int mod = g_opt.prime;

    printf("in synd2\n");

    for (i = 0; i < kk; i++)
    {
        syn[i] = 0;
        s = 0;
        for (j = 0; j < dim; j++)
            s = (unsigned short)((s + (long long)zz[j] * mat[j][i]) % mod);
        syn[i] = s;
    }

    f_op = setpol(syn, kk);
    printpol(o2v(f_op));
    printf(" syn=============\n");

    return f_op;
}

// chen探索
vec chen(vec f)
{
    vec e = {0};
    int i, n, x = 0, count = 0;
    unsigned short z;
    int dim = g_opt.dim;
    int mod = g_opt.prime;

    n = deg(f);
    for (x = 0; x < dim; x++)
    {
        z = 0;
        for (i = 0; i < n + 1; i++)
        {
            if (f.x[i] > 0)
                z = (unsigned short)((z + (long long)pow_mod_u16(x, i, mod) * f.x[i]) % mod);
        }
        if (z % mod == 0 && count < DEG)
        {
            e.x[count] = (unsigned short)x;
            count++;
            printf("change %d\n", x);
        }
    }

    return e;
}

typedef struct
{
    vec f;
    vec g;
    vec h;
} ymo;

vec pmul(vec a, vec b)
{
    int i, j, k, l;
    vec c = {0};
    int mod = g_opt.prime;

    k = deg(a) + 1;
    l = deg(b) + 1;

    for (i = 0; i < k; i++)
    {
        for (j = 0; j < l; j++)
            if (a.x[i] > 0 && i + j < DEG)
                c.x[i + j] = (unsigned short)((c.x[i + j] + (long long)a.x[i] * b.x[j]) % mod);
    }
    return c;
}

ymo bm_itr(unsigned short s[])
{
    vec U1[2][2] = {0}, U2[2][2][2] = {0};
    int m = 0, d = 0, p = 0, myu = 0;
    ymo t = {0};
    int k_deg = g_opt.k_deg;
    int t_cap = g_opt.t_cap;
    unsigned short mod = (unsigned short)g_opt.prime;

    U2[0][0][0].x[0] = 1;
    U2[0][1][1].x[0] = 1;

    for (m = 0; m < k_deg; m++)
    {
        d = deg(U2[0][0][0]);
        p = 2 * d - m - 1;
        myu = 0;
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
        else if (myu > 0 && p < 0)
        {
            p = -p;
            if (p < DEG)
                U1[0][0].x[p] = 1;
            U1[0][1].x[0] = (unsigned short)((mod - (myu % mod)) % mod);
            U1[1][0].x[0] = oinv((unsigned short)myu, mod);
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
    if (deg(t.f) <= t_cap)
    {
        printsage(t.f);
        printf(" ==chen00\n");
        return t;
    }
    t.f = U2[1][0][0];
    printsage(t.f);
    printf("baka\n");
    exit(1);
}

static vec rand_poly(int max_deg)
{
    vec p = {0};
    int mod = g_opt.prime;
    for (int i = 0; i <= max_deg; i++)
        p.x[i] = (unsigned short)(rand() % mod);
    return p;
}

static vec rand_sparse_poly(int max_deg, int w)
{
    vec p = {0};
    int cnt = 0;
    int mod = g_opt.prime;
    while (cnt < w)
    {
        int idx = rand() % (max_deg + 1);
        if (p.x[idx] == 0)
        {
            p.x[idx] = (unsigned short)((rand() % (mod - 1)) + 1);
            printf("rand_sparse_poly: set p.x[%d] = %u\n", idx, p.x[idx]);
            cnt++;
        }
    }
    return p;
}

void verify_puzzle_identity(void)
{
    vec h  = rand_poly(4);
    vec y  = rand_poly(4);
    vec x  = rand_poly(3);
    vec r1 = rand_poly(3);
    vec r2 = rand_poly(3);
    vec m  = rand_poly(2);
    vec e  = rand_poly(2);

    vec u = vadd(r1, vmul(h, r2));
    vec s = vadd(x, vmul(h, y));
    vec v = vadd(vadd(vmul(s, r2), e), m);

    vec lhs  = vsub(v, vmul(u, y));
    vec rhs  = vadd(vadd(vsub(vmul(x, r2), vmul(r1, y)), m), e);
    vec diff = vsub(lhs, rhs);

    printf("[1. IDENTITY] v - u*y == x*r2 - r1*y + m + e : %s (diff_zero=%d)\n",
           veq(lhs, rhs) ? "OK" : "NG", vis_zero(diff));
}

void verify_low_weight_decoding(void)
{
    const int max_deg = g_opt.dim - 1;
    vec h  = rand_poly(max_deg);
    vec x  = rand_sparse_poly(max_deg, 6);
    vec y  = rand_sparse_poly(max_deg, 6);
    vec s  = vadd(x, vmul(h, y));

    vec r1 = rand_sparse_poly(max_deg, 5);
    vec r2 = rand_sparse_poly(max_deg, 5);
    vec e  = rand_sparse_poly(max_deg, 6);
    vec m  = {0};

    vec u = vadd(r1, vmul(h, r2));
    vec v = vadd(vadd(vmul(s, r2), e), m);

    vec err_total = vsub(vsub(v, vmul(u, y)), m);
    int wt_total = vweight(err_total);

    printf("[2. WEIGHT] wt(v)=%d, wt(v-u*y-m)=%d (T=%d) => %s\n",
           vweight(v), wt_total, g_opt.t_cap, (wt_total <= g_opt.t_cap) ? "OK" : "WARN");
}

/* 多項式の係数を逆順にする（相反多項式 X^d * f(1/X)） */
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

/* 多項式微分 f'(X) mod P */
static vec vderiv(vec f)
{
    vec df = {0};
    int d = deg(f);
    int mod = g_opt.prime;
    for (int i = 1; i <= d; i++)
    {
        long long v_val = (long long)f.x[i] * i;
        df.x[i - 1] = (unsigned short)(v_val % mod);
    }
    return df;
}

/* 多項式 f(X) を X^trunc で打ち切る */
static vec vtrunc(vec f, int trunc_len)
{
    vec r = {0};
    int mod = g_opt.prime;
    int limit = (DEG < trunc_len) ? DEG : trunc_len;
    for (int i = 0; i < limit; i++)
        r.x[i] = (unsigned short)(f.x[i] % mod);
    return r;
}

/* 点 x における多項式評価 f(x) mod P */
static unsigned short veval(vec f, int x_val)
{
    long long acc = 0;
    int d = deg(f);
    int mod = g_opt.prime;
    for (int i = 0; i <= d; i++)
    {
        if (f.x[i] == 0)
            continue;
        acc = (acc + (long long)f.x[i] * pow_mod_u16(x_val, i, mod)) % mod;
    }
    return (unsigned short)(acc % mod);
}

static vec forney_goppa(vec bmf, vec syn_raw, const int positions[], int cnt)
{
    vec e_est = {0};
    vec lam = bmf;
    int k_deg = g_opt.k_deg;
    unsigned short mod = (unsigned short)g_opt.prime;
    unsigned short c0 = (unsigned short)(lam.x[0] % mod);
    if (c0 == 0)
    {
        printf("  [FORNEY2] Lambda(0)=0 : 位置0が含まれる等で正規化不可\n");
        return e_est;
    }
    unsigned short ic = oinv(c0, mod);
    for (int i = 0; i < DEG; i++)
        lam.x[i] = (unsigned short)(((long long)lam.x[i] * ic) % mod);

    vec om = vtrunc(vmul(syn_raw, lam), k_deg);
    vec dl = vderiv(lam);

    for (int k = 0; k < cnt; k++)
    {
        int a = positions[k];
        if (a == 0)
            continue;
        unsigned short ia  = oinv((unsigned short)a, mod);
        long long num = veval(om, ia);
        long long den = veval(dl, ia);
        long long wk  = mat[a][0] % mod;
        if (den == 0 || wk == 0)
        {
            printf("  [FORNEY2 WARN] pos=%d で分母0\n", a);
            continue;
        }
        long long val = num * oinv((unsigned short)den, mod) % mod;
        val = val * oinv((unsigned short)wk, mod) % mod;
        val = val * a % mod;
        val = (mod - val) % mod;
        e_est.x[a] = (unsigned short)val;
    }
    return e_est;
}

static vec forney_estimate(vec lambda, vec omega, const int positions[], int cnt, int negate)
{
    vec e_est = {0};
    vec dlambda = vderiv(lambda);
    unsigned short mod = (unsigned short)g_opt.prime;

    for (int k = 0; k < cnt; k++)
    {
        int pos = positions[k];
        unsigned short inv_pos = oinv((unsigned short)(pos % mod), mod);

        unsigned short num = veval(omega, inv_pos);
        unsigned short den = veval(dlambda, inv_pos);
        if (den == 0)
        {
            printf("  [FORNEY WARN] pos=%d で Lambda'(inv)=0\n", pos);
            continue;
        }

        unsigned short inv_den = oinv(den, mod);
        long long val = (long long)num * inv_den % mod;
        if (negate)
            val = (mod - val) % mod;
        e_est.x[pos] = (unsigned short)val;
    }
    return e_est;
}

vec bibun(vec a)
{
    vec b = {0};
    int d = deg(a);
    int mod = g_opt.prime;
    for (int i = 1; i <= d; i++)
        b.x[i - 1] = (unsigned short)(((long long)a.x[i] * i) % mod);
    return b;
}

int poly_eval(vec p, int d, int x)
{
    long long res = 0;
    long long power = 1;
    int mod = g_opt.prime;
    for (int i = 0; i <= d; i++)
    {
        res = (res + (long long)p.x[i] * power) % mod;
        power = (power * (x % mod)) % mod;
    }
    return (int)(res % mod);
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

void synd_goppa(const unsigned short *e_vec, const unsigned short *g_arr, int t, unsigned short *S)
{
    int dim = g_opt.dim;
    int mod = g_opt.prime;
    memset(S, 0, (size_t)t * sizeof *S);
    for (int j = 0; j < dim; j++)
    {
        if (!e_vec[j]) continue;
        long long ga = 0;
        for (int i = t; i >= 0; i--) ga = (ga * j + g_arr[i]) % mod;
        int inv_ga = ainv((int)ga, mod);
        if (inv_ga < 0) continue;
        long long c = (long long)e_vec[j] * inv_ga % mod;
        long long k = (mod - c) % mod, q = g_arr[t];
        for (int i = t - 1; i >= 0; i--)
        {
            S[i] = (unsigned short)((S[i] + k * q) % mod);
            q = (g_arr[i] + (long long)j * q) % mod;
        }
    }
}

int forney_error_value(ymo t, int error_pos, int deg_f)
{
    vec lambda = vrev(t.f);
    int d = deg(lambda);
    int mod = g_opt.prime;
    if (d <= 0)
        return 0;

    vec L_prime = bibun(lambda);
    int eval_pt = error_pos % mod;
    int w = poly_eval(t.h, deg(t.h), eval_pt);
    int l_prime_val = poly_eval(L_prime, (deg_f > 0) ? (deg_f - 1) : 0, eval_pt);
    if (l_prime_val == 0)
        return 0;

    int l_inv = ainv(l_prime_val, mod);
    if (l_inv < 0)
        return 0;

    return (int)(((long long)w * l_inv) % mod);
}

static int solve_error_values_linear(const int pos[], int t, const unsigned short s[], vec *out_e)
{
    int k_deg = g_opt.k_deg;
    int mod = g_opt.prime;
    if (t <= 0 || t > k_deg)
        return 0;

    int aug[K][K + 1];
    memset(aug, 0, sizeof(aug));

    for (int row = 0; row < t; row++)
    {
        for (int col = 0; col < t; col++)
            aug[row][col] = (int)(mat[pos[col]][row] % mod);
        aug[row][t] = (int)(s[row] % mod);
    }

    for (int col = 0; col < t; col++)
    {
        int piv = col;
        while (piv < t && (aug[piv][col] % mod) == 0)
            piv++;
        if (piv == t)
            return 0;

        if (piv != col)
        {
            for (int k = col; k <= t; k++)
            {
                int tmp = aug[col][k];
                aug[col][k] = aug[piv][k];
                aug[piv][k] = tmp;
            }
        }

        int inv_piv = ainv(aug[col][col], mod);
        if (inv_piv < 0)
            return 0;

        for (int k = col; k <= t; k++)
            aug[col][k] = (int)(((long long)aug[col][k] * inv_piv) % mod);

        for (int row = 0; row < t; row++)
        {
            if (row == col)
                continue;
            int factor = aug[row][col] % mod;
            for (int k = col; k <= t; k++)
            {
                long long v_val = (long long)aug[row][k] - (long long)factor * aug[col][k];
                v_val %= mod;
                if (v_val < 0)
                    v_val += mod;
                aug[row][k] = (int)v_val;
            }
        }
    }

    vec e_out = {0};
    for (int i = 0; i < t; i++)
        e_out.x[pos[i]] = (unsigned short)(aug[i][t] % mod);
    *out_e = e_out;
    return 1;
}

static void dump_error_vectors(const char *tag, vec err_total, vec e_est, const int positions[], int cnt)
{
    int mod = g_opt.prime;
    printf("  [%s] eq=%d\n", tag, veq(err_total, e_est));
    for (int k = 0; k < cnt; k++)
    {
        int p = positions[k];
        unsigned short t_val = err_total.x[p];
        unsigned short f_val = e_est.x[p];
        unsigned short diff = (unsigned short)((t_val + mod - f_val) % mod);
        printf("    pos=%5d : true=%5u  est=%5u  diff=%5u\n", p, t_val, f_val, diff);
    }
}

#ifndef WX
#define WX 6
#endif
#ifndef WY
#define WY 6
#endif
#ifndef WR1
#define WR1 5
#endif
#ifndef WR2
#define WR2 5
#endif
#ifndef WE
#define WE 6
#endif
#ifndef NERR
#define NERR 0
#endif

static vec rand_error_vec(int nerr)
{
    vec p = {0};
    int cnt = 0;
    int dim = g_opt.dim;
    int mod = g_opt.prime;
    while (cnt < nerr)
    {
        int idx = 1 + rand() % (dim - 1);
        if (p.x[idx] == 0)
        {
            p.x[idx] = (unsigned short)((rand() % (mod - 1)) + 1);
            cnt++;
        }
    }
    return p;
}

void verify_full_decoding(void)
{
    const int max_deg = g_opt.dim - 1;
    int dim = g_opt.dim;
    int k_deg = g_opt.k_deg;
    int t_cap = g_opt.t_cap;
    vec err_total, u = {0}, v = {0}, y = {0}, e = {0}, expected = {0};

    if (NERR > 0)
    {
        if (NERR > t_cap)
        {
            printf("[3. FULL DECODE] NERR=%d > T=%d: 訂正限界超え。-k を増やして T を大きくしてください\n", NERR, t_cap);
            return;
        }
        err_total = rand_error_vec(NERR);
        expected = err_total;
    }
    else
    {
        vec h  = rand_poly(max_deg);
        vec x  = rand_sparse_poly(max_deg, WX);
        y      = rand_sparse_poly(max_deg, WY);
        vec s  = vadd(x, vmul_cyc(h, y));

        vec r1 = rand_sparse_poly(max_deg, WR1);
        vec r2 = rand_sparse_poly(max_deg, WR2);
        e      = rand_sparse_poly(max_deg, WE);

        u = vadd(r1, vmul_cyc(h, r2));
        v = vadd(vmul_cyc(s, r2), e);

        err_total = vsub(v, vmul_cyc(u, y));
        expected  = vadd(vsub(vmul_cyc(x, r2), vmul_cyc(r1, y)), e);
    }

    printf("[3. FULL DECODE] eq=%d, wt=%d (T=%d)\n",
           veq(err_total, expected), vweight(err_total), t_cap);

    if (vweight(err_total) > t_cap)
    {
        printf("  誤り重み %d > T=%d のため復号不可。\n", vweight(err_total), t_cap);
        return;
    }

    printf("  実際のエラー位置: ");
    for (int i = 0; i < dim; i++)
        if (err_total.x[i] != 0)
            printf("%d ", i);
    printf("\n");

    OP syn_pol = synd(err_total.x, k_deg);
    vec syn_vec = o2v(syn_pol);
    ymo bm = bm_itr(syn_vec.x);

    vec syn_raw = {0};
    for (int i = 0; i < k_deg; i++)
        syn_raw.x[i] = syn_vec.x[k_deg - 1 - i];

    vec lambda = vrev(bm.f);
    vec omega  = vtrunc(vmul(syn_raw, lambda), k_deg);

    int positions[N], cnt = 0;
    for (int i = 0; i < dim; i++)
        if (veval(lambda, i) == 0)
            positions[cnt++] = i;

    printf("  見つかった位置数=%d\n", cnt);

    vec e_forney = forney_estimate(lambda, omega, positions, cnt, 0);
    vec e_forney_neg = vsub((vec){0}, e_forney);
    dump_error_vectors("FORNEY", err_total, e_forney, positions, cnt);
    printf("  [FORNEY] eq(e)=%d, eq(-e)=%d\n",
           veq(e_forney, err_total), veq(e_forney_neg, err_total));

    vec e_f2 = forney_goppa(bm.f, syn_raw, positions, cnt);
    dump_error_vectors("FORNEY_GOPPA", err_total, e_f2, positions, cnt);

    vec e_lin = {0};
    if (solve_error_values_linear(positions, cnt, syn_raw.x, &e_lin))
    {
        dump_error_vectors("LINEAR_RAW", err_total, e_lin, positions, cnt);
        if (NERR == 0)
        {
            vec recovered = vsub(vsub(v, vmul_cyc(u, y)), e_lin);
            printf("  [RECOVER] eq(v-u*y-e_lin, x*r2-r1*y+e - e_lin)=%d\n",
                   veq(recovered, vsub(expected, e_lin)));
        }
    }

    struct { const char *name; vec om; } om_cands[3] = {
        { "trunc(syn_raw*lam)", omega },
        { "bm.g",               bm.g },
        { "bm.h",               bm.h },
    };
    for (int c = 0; c < 3; c++)
    {
        vec e_f = forney_estimate(lambda, om_cands[c].om, positions, cnt, 0);
        printf("  [FORNEY %-18s] eq=%d eq_neg=%d\n",
               om_cands[c].name,
               veq(e_f, err_total),
               veq(vsub((vec){0}, e_f), err_total));
    }
}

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
    int k_deg = g_opt.k_deg;
    int dim = g_opt.dim;
    int mod = g_opt.prime;

    for (;;)
    {
        for (int i = 0; i < k_deg; i++)
            gpoly[i] = (unsigned short)rnd_range(mod);
        gpoly[k_deg] = 1;

        int ok = 1;
        for (int a = 0; a < dim && ok; a++)
        {
            long long acc = 0;
            for (int i = k_deg; i >= 0; i--)
                acc = (acc * a + gpoly[i]) % mod;
            if (acc == 0)
                ok = 0;
        }
        if (ok)
            break;
    }
    for (int a = 0; a < dim; a++)
    {
        long long acc = 0;
        for (int i = k_deg; i >= 0; i--)
            acc = (acc * a + gpoly[i]) % mod;
        int inv = ainv((int)acc, mod);
        mat[a][0] = (unsigned short)(inv < 0 ? 0 : inv);
    }
}

static void pke_encrypt(const unsigned char *m, unsigned short *s)
{
    static unsigned short v_arr[N];
    int dim = g_opt.dim;
    int mod = g_opt.prime;
    int k_deg = g_opt.k_deg;
    int pt_len = g_opt.pt_len;
    int rnd_len = g_opt.err_wt;

    memset(v_arr, 0, sizeof v_arr);

    for (int i = 0; i < pt_len; i++)
        v_arr[1 + i] = (unsigned short)(m[i] + 1);

    int half = dim / 2;
    int span = dim - half;
    if (span > 0)
    {
        for (int c = 0; c < rnd_len;)
        {
            int p_idx = half + rnd_range(span);
            if (v_arr[p_idx] == 0)
            {
                v_arr[p_idx] = (unsigned short)(1 + rnd_range(mod - 1));
                c++;
            }
        }
    }
    synd_goppa(v_arr, gpoly, k_deg, s);
}

static void synd_to_raw(const unsigned short *s, unsigned short *T_)
{
    int k_deg = g_opt.k_deg;
    int mod = g_opt.prime;
    for (int m = 0; m < k_deg; m++)
    {
        long long acc = s[k_deg - 1 - m] % mod;
        for (int k = 0; k < m; k++)
            acc = (acc + (long long)gpoly[k_deg - m + k] * T_[k]) % mod;
        T_[m] = (unsigned short)((mod - acc) % mod);
    }
}

static int pke_decrypt(const unsigned short *s, unsigned char *pt)
{
    vec raw = {0}, sv = {0};
    unsigned short T_[K];
    int k_deg = g_opt.k_deg;
    int dim = g_opt.dim;
    int pt_len = g_opt.pt_len;

    synd_to_raw(s, T_);
    for (int i = 0; i < k_deg; i++)
    {
        raw.x[i] = T_[i];
        sv.x[k_deg - 1 - i] = T_[i];
    }
    if (vis_zero(raw))
        return 0;

    ymo bm = bm_itr(sv.x);
    vec lambda = vrev(bm.f);
    int positions[N], cnt = 0;
    for (int i = 0; i < dim; i++)
        if (veval(lambda, i) == 0)
            positions[cnt++] = i;
    if (cnt != deg(bm.f))
    {
        printf("  [DECRYPT] 根の数 %d != deg %d : 復号失敗\n", cnt, deg(bm.f));
        return 0;
    }

    vec e_est = forney_goppa(bm.f, raw, positions, cnt);

    static unsigned short s2[K];
    synd_goppa(e_est.x, gpoly, k_deg, s2);
    if (memcmp(s, s2, (size_t)k_deg * sizeof(unsigned short)) != 0)
    {
        printf("  [DECRYPT] 再暗号化チェック不一致 : 復号失敗\n");
        return 0;
    }
    for (int i = 0; i < pt_len; i++)
    {
        unsigned short x = e_est.x[1 + i];
        if (x < 1 || x > 256)
            return 0;
        pt[i] = (unsigned char)(x - 1);
    }
    return 1;
}

static void print_usage(const char *prog)
{
    printf("Usage: %s [options] [plaintext]\n", prog);
    printf("Options:\n");
    printf("  -p PRIME     素体（法 P）を指定 (素数, 257 <= P <= N=%d)\n", N);
    printf("  -n DIM       次元（ベクトル長）を指定 (2 <= DIM <= N=%d, DIM <= P)\n", N);
    printf("  -k DEG       多項式次数 / シンドローム長 K を指定 (2 <= DEG <= K=%d)\n", K);
    printf("  -m LEN       メッセージ長 PT_LEN を指定 (1 <= LEN < DIM/2)\n");
    printf("  -w WEIGHT    エラーの重み（ランダム誤り数）を指定 (0 <= WEIGHT <= DIM/2)\n");
    printf("  --verify     検証ルートを実行\n");
    printf("  -h, --help   このヘルプを表示\n");
}

static int parse_int(const char *opt, const char *val, int *out)
{
    char *end = NULL;
    long v_long = strtol(val, &end, 10);
    if (!val || *val == '\0' || (end && *end != '\0'))
    {
        fprintf(stderr, "Error: %s の値が整数ではありません: %s\n", opt, val ? val : "(null)");
        return 0;
    }
    *out = (int)v_long;
    return 1;
}

int main(int argc, char **argv)
{
    srand(rnd32());

    int do_verify = 0;
    int set_err_wt = 0;

    for (int i = 1; i < argc; i++)
    {
        if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0)
        {
            print_usage(argv[0]);
            return 0;
        }
        else if (strcmp(argv[i], "--verify") == 0)
        {
            do_verify = 1;
        }
        else if (strcmp(argv[i], "-p") == 0)
        {
            if (i + 1 >= argc || !parse_int("-p", argv[++i], &g_opt.prime))
                return 2;
        }
        else if (strcmp(argv[i], "-n") == 0)
        {
            if (i + 1 >= argc || !parse_int("-n", argv[++i], &g_opt.dim))
                return 2;
        }
        else if (strcmp(argv[i], "-k") == 0)
        {
            if (i + 1 >= argc || !parse_int("-k", argv[++i], &g_opt.k_deg))
                return 2;
        }
        else if (strcmp(argv[i], "-m") == 0)
        {
            if (i + 1 >= argc || !parse_int("-m", argv[++i], &g_opt.pt_len))
                return 2;
        }
        else if (strcmp(argv[i], "-w") == 0)
        {
            if (i + 1 >= argc || !parse_int("-w", argv[++i], &g_opt.err_wt))
                return 2;
            set_err_wt = 1;
        }
        else if (argv[i][0] == '-')
        {
            fprintf(stderr, "Error: 不明なオプションです: %s\n", argv[i]);
            print_usage(argv[0]);
            return 2;
        }
        else
        {
            g_opt.msg = argv[i];
        }
    }

    if (!set_err_wt)
        g_opt.err_wt = g_opt.pt_len;

    if (!is_prime_int(g_opt.prime) || g_opt.prime < 257 || g_opt.prime > N)
    {
        fprintf(stderr, "Error: -p は 257 以上 %d 以下の素数を指定してください (現在: %d)\n", N, g_opt.prime);
        return 2;
    }
    if (g_opt.dim < 2 || g_opt.dim > N || g_opt.dim > g_opt.prime)
    {
        fprintf(stderr, "Error: -n は 2 以上 min(N=%d, P=%d) 以下を指定してください (現在: %d)\n", N, g_opt.prime, g_opt.dim);
        return 2;
    }
    if (g_opt.k_deg < 2 || g_opt.k_deg > K)
    {
        fprintf(stderr, "Error: -k は 2 以上 %d 以下を指定してください (現在: %d)\n", K, g_opt.k_deg);
        return 2;
    }
    g_opt.t_cap = g_opt.k_deg / 2;

    if (g_opt.pt_len < 1 || 1 + g_opt.pt_len > g_opt.dim / 2)
    {
        fprintf(stderr, "Error: -m は 1 以上 (dim/2 - 1=%d) 以下を指定してください (現在: %d)\n", g_opt.dim / 2 - 1, g_opt.pt_len);
        return 2;
    }
    if (g_opt.err_wt < 0 || g_opt.err_wt > g_opt.dim - g_opt.dim / 2)
    {
        fprintf(stderr, "Error: -w は 0 以上 %d 以下を指定してください (現在: %d)\n", g_opt.dim - g_opt.dim / 2, g_opt.err_wt);
        return 2;
    }
    if (g_opt.pt_len + g_opt.err_wt > g_opt.t_cap)
    {
        fprintf(stderr, "[WARN] PT_LEN + ERR_WT (%d) > T (%d) : 復号失敗する可能性があります\n",
                g_opt.pt_len + g_opt.err_wt, g_opt.t_cap);
    }

    if (do_verify)
    {
        verify_puzzle_identity();
        verify_low_weight_decoding();
        vv(g_opt.k_deg);
        verify_full_decoding();
        return 0;
    }

    unsigned char *pt = (unsigned char *)calloc((size_t)g_opt.pt_len, 1);
    unsigned char *dec = (unsigned char *)calloc((size_t)g_opt.pt_len, 1);
    if (!pt || !dec)
    {
        fprintf(stderr, "Error: メモリ確保に失敗しました\n");
        free(pt);
        free(dec);
        return 1;
    }

    size_t ml = strlen(g_opt.msg);
    memcpy(pt, g_opt.msg, ml > (size_t)g_opt.pt_len ? (size_t)g_opt.pt_len : ml);

    printf("P=%d N=%d K=%d T=%d  PT_LEN=%d RND_LEN=%d (誤り重み %d)\n",
           g_opt.prime, g_opt.dim, g_opt.k_deg, g_opt.t_cap,
           g_opt.pt_len, g_opt.err_wt, g_opt.pt_len + g_opt.err_wt);
    pke_keygen();
    printf("[KEYGEN] done\n");

    static unsigned short s[K];
    pke_encrypt(pt, s);
    printf("[ENC] ciphertext = %d symbols (mod %d)\n", g_opt.k_deg, g_opt.prime);

    int ok = pke_decrypt(s, dec);
    printf("[DEC] %s : \"%.*s\"\n", ok ? "OK" : "FAIL", g_opt.pt_len, dec);
    printf("[CHECK] plaintext match = %d\n", ok && memcmp(pt, dec, (size_t)g_opt.pt_len) == 0);

    free(pt);
    free(dec);
    return 0;
}
