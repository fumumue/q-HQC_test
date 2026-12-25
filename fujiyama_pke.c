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

unsigned short g[K + 1] = {0};

// ランダム多項式の生成
static void
ginit(void)
{
    int j, count = 0, k = 0;
    unsigned short gg[K + 1] = {0};

    printf("in ginit\n");

    g[K] = 1;
    g[0] = rand() % N;
    k = rand() % (K - 1);
    if (k > 0)
    {
        while (count < k)
        {
            printf("in whule\n");
            j = rand() % (K);
            if (j < K && j > 0 && g[j] == 0)
            {
                g[j] = rand() % N;
                count++;
            }
        }
    }

    for (j = 0; j < K + 1; j++)
        gg[j] = g[K - j];

    memcpy(g, gg, sizeof(g));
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

    printf("c=%d\n", c);
    b = f;
    k = deg(b);
    printpol(b);
    printf(" =b debugi\n");
    for (i = 0; i < k + 1; i++)
    {
        h.x[i] = (c * b.x[i]) % N;
    }
    printpol(h);
    printf(" =h in kof2\n");
    return h;
}

vec vadd(vec a, vec b)
{
    int i;
    vec c = {0};

    for (i = 0; i < DEG; i++)
        c.x[i] = (a.x[i] + b.x[i]) % N;

    return c;
}

/* 法 N 上の多項式減算 (a - b) mod N */
vec vsub(vec a, vec b)
{
    int i;
    vec c = {0};

    for (i = 0; i < DEG; i++)
        c.x[i] = (unsigned short)((a.x[i] + N - (b.x[i] % N)) % N);

    return c;
}

/* 全係数が一致するか判定 */
int veq(vec a, vec b)
{
    for (int i = 0; i < DEG; i++)
    {
        if ((a.x[i] % N) != (b.x[i] % N))
            return 0;
    }
    return 1;
}

/* ゼロ多項式判定 */
int vis_zero(vec a)
{
    for (int i = 0; i < DEG; i++)
    {
        if ((a.x[i] % N) != 0)
            return 0;
    }
    return 1;
}

/* ハミング重み */
int vweight(vec a)
{
    int w = 0;
    for (int i = 0; i < DEG; i++)
    {
        if ((a.x[i] % N) != 0)
            w++;
    }
    return w;
}

int mul = 0, mul2 = 0;
vec vmul(vec a, vec b)
{
    int i, j, k, l;
    vec c = {0};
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
                c.x[i + j] += (a.x[i] * b.x[j]) % N;
                c.x[i + j] %= N;
            }
        }
    }

    return c;
}

/* 巡回畳み込み (a * b) mod (X^N - 1), 係数は mod N */
vec vmul_cyc(vec a, vec b)
{
    vec c = {0};
    int k = deg(a);
    int l = deg(b);

    for (int i = 0; i <= k; i++)
    {
        if (a.x[i] == 0)
            continue;
        for (int j = 0; j <= l; j++)
        {
            if (b.x[j] == 0)
                continue;
            int idx = (i + j) % N;
            c.x[idx] = (unsigned short)((c.x[idx] + a.x[i] * b.x[j]) % N);
        }
    }
    return c;
}

unsigned short vb[K * 2][N] = {0};
unsigned short gt[K * 2][K * 2] = {0};

void van(int kk)
{
    int i, j;

    printf("van der\n");

    for (i = 0; i < N; i++)
    {
        mat[i][0] = vb[0][i] = 1;
        printf("%d,", vb[0][i]);
    }
    printf("\n");

    for (i = 1; i < kk; i++)
    {
        for (j = 0; j < N; j++)
        {
            vb[i][j] = mltn(i, j);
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
    OP g;
    vec v = {0};
    int i;

    for (i = 0; i < n; i++)
    {
        v.x[n - 1 - i] = f[i];
    }

    g = v2o(v);

    return g;
}

OP mkpol()
{
    int i, j, k, flg, ii = 0;
    OP w = {0};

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

        for (i = 0; i < K; i++)
        {
            if (g[K - 1] > 0)
                flg = 1;
            if (i % 2 == 1 && g[i] > 0 && i < K)
                k++;
        }

        if ((k > 0 && flg == 0) || (k > 1 && flg == 1))
        {
            w = setpol(g, K + 1);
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
            return j - 1;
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
    int d = deg((v)) + 1;

    for (int i = 0; i < d; i++)
    {
        if (v.x[i] > 0)
            u = (u + (v.x[i] * mltn(i, x))) % N;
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
    return (oinv(a, N) * b);
}

// 多項式を単行式で割る
oterm vLTdiv(vec f, oterm t)
{
    oterm tt = {0}, s = {0};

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
        s.a = (tt.a * oinv(t.a, N)) % N;
        s.n = tt.n;
    }

    return s;
}

// 多項式を項ずつ掛ける
vec vterml(vec f, oterm t)
{
    int i;
    vec h = {0};

    for (i = 0; i < DEG; i++)
    {
        if (f.x[i] > 0 && i + t.n < DEG)
            h.x[i + t.n] = (f.x[i] * t.a) % N;
    }

    return h;
}

int vm = 0;
// 多項式の剰余を取る
vec vmod(vec f, vec g)
{
    vec h = {0};
    oterm b = {0}, c = {0};

    vm++;
    if (vLT(f).n < vLT(g).n)
        return f;

    b = vLT(g);

    while (1)
    {
        c = vLTdiv(f, b);
        h = vterml(g, c);
        f = vadd(f, h);
        if (deg((f)) == 0 || deg((g)) == 0)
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
                c.x[i + j] += (a.x[i] * b.x[j]) % N;
                c.x[i + j] %= N;
            }
        }
    }

    return c;
}

int cnty = 0;
vec vpp(vec f, vec mod)
{
    int i;
    vec s = f;

    for (i = 1; i < E + 1; i++)
        s = vmod(vmul_2(s, s), mod);

    return s;
}

// gcd
vec vgcd(vec xx, vec yy)
{
    vec tt = {0}, tmp, h = {0};

    h.x[0] = 1;
    if (deg((xx)) < deg((yy)))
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

    for (i = 0; i < K; i++)
    {
        p = a.x[i][i];

        for (j = 0; j < (K + 1); j++)
            a.x[i][j] = (a.x[i][j] * oinv(p, N)) % N;

        for (j = 0; j < K; j++)
        {
            if (i != j)
            {
                d = a.x[j][i];
                for (k = i; k < (K + 1); k++)
                    a.x[j][k] = (a.x[j][k] + d * a.x[i][k]) % N;
            }
        }
    }
    vec x = {0};
    for (i = 0; i < K; i++)
    {
        v.x[i] = a.x[i][K];
        x.x[i + 1] = v.x[i];
    }
    x.x[0] = 1;

    OP pol = setpol(x.x, K + 1);
    printpol(o2v(pol));
    printf(" ==key\n");
    for (i = 0; i < N; i++)
    {
        if (trace(pol, i) % N == 0)
            printf("uz%d i=%d\n", i, i);
    }
    return v;
}

vec sol(MTX a)
{
    unsigned int p, d;
    int i, j, k;

    for (i = 0; i < K / 2; i++)
    {
        p = (unsigned int)a.x[i][i];

        for (j = 0; j < (K / 2 + 1); j++)
            a.x[i][j] = (short)((a.x[i][j] * oinv((unsigned short)p, N)) % N);

        for (j = 0; j < K / 2; j++)
        {
            if (i != j)
            {
                d = (unsigned int)a.x[j][i];
                for (k = i; k < (K / 2 + 1); k++)
                {
                    unsigned int rhs = (d * (unsigned int)a.x[i][k]) % N;
                    if ((unsigned int)a.x[j][k] > rhs)
                        a.x[j][k] = (short)((unsigned int)a.x[j][k] - rhs);
                    else
                        a.x[j][k] = (short)((N + ((int)a.x[j][k] - (int)rhs)) % N);
                }
            }
        }
    }
    vec x = {0};
    for (i = 0; i < K / 2; i++)
    {
        if (N > a.x[i][K / 2])
            x.x[K / 2 - i] = (unsigned short)((N - a.x[i][K / 2]) % N);
        else
            x.x[K / 2 - i] = (unsigned short)(a.x[i][K / 2] % N);
    }
    x.x[0] = 1;

    vec vv = {0};
    OP pol = setpol(x.x, K / 2 + 1);
    for (i = 0; i < N; i++)
    {
        if (trace(pol, (unsigned short)i) % N == 0)
            vv.x[i] = 1;
    }
    return vv;
}

vec sol_var(MTX a)
{
    unsigned int p, d;
    int i, j, k;
    vec v = {0};

    for (i = 0; i < K / 2; i++)
    {
        p = a.x[i][i];

        for (j = 0; j < (K / 2 + 1); j++)
            a.x[i][j] = (a.x[i][j] * oinv(p, N)) % N;

        for (j = 0; j < K / 2; j++)
        {
            if (i != j)
            {
                d = a.x[j][i];
                for (k = i; k < (K / 2 + 1); k++)
                {
                    if (a.x[j][k] > (d * a.x[i][k]) % N)
                        a.x[j][k] -= (d * a.x[i][k]) % N;
                    else
                        a.x[j][k] = (N + (a.x[j][k] - (d * a.x[i][k]) % N)) % N;
                }
            }
        }
    }
    vec x = {0};
    for (i = 0; i < K / 2; i++)
    {
        if (N > a.x[i][K / 2])
            x.x[K / 2 - i] = (N - a.x[i][K / 2]) % N;
        else
            x.x[K / 2 - i] = a.x[i][K / 2] % N;
    }
    x.x[0] = 1;

    vec vv = {0};
    OP pol = setpol(x.x, K / 2 + 1);
    for (i = 0; i < N; i++)
    {
        if (trace(pol, i) % N == 0)
            vv.x[i] = 1;
    }
    return vv;
}

vec mkd(OP w, int kk)
{
    unsigned short tr[N] = {0};
    unsigned short ta[N] = {0};
    vec r = {0};

aa:
    memset(mat, 0, sizeof(mat));
    w = mkpol();
    r = o2v(w);
    memset(ta, 0, sizeof(ta));

    for (int i = 0; i < N; i++)
    {
        ta[i] = trace(w, i);
        if (ta[i] == 0)
            goto aa;
    }
    for (int i = 0; i < N; i++)
        tr[i] = oinv(ta[i], N);
    memset(g, 0, sizeof(g));

    van(kk);
    ogt(r.x, kk);

    for (int i = 0; i < M; i++)
    {
        for (int j = 0; j < K; j++)
            mat[i][j] = (vb[j][i] * tr[i]) % N;
    }
    return o2v(w);
}

void vv(int kk)
{
    int i, j;
    OP r = mkpol();
    unsigned short tr[N];
    unsigned short ta[N] = {0};

    printf("van der\n");
    van(K);

aa:
    r = mkpol();

    for (i = 0; i < N; i++)
    {
        ta[i] = trace(r, i);
        if (ta[i] == 0)
        {
            printf("trace 0 @ %d\n", i);
            goto aa;
        }
    }

    for (i = 0; i < N; i++)
        tr[i] = oinv(ta[i], N);

    for (i = 0; i < N; i++)
    {
        for (j = 0; j < kk; j++)
            mat[i][j] = (vb[j][i] * tr[i]) % N;
    }
    for (i = 0; i < K; i++)
    {
        for (j = 0; j < N; j++)
            printf("c%d,", mat[j][i]);
        printf("\n");
    }
}

void mkerr(unsigned short *z1, int num)
{
    int j = 0, l;

    memset(z1, 0, sizeof(unsigned short) * N);

    while (j < num)
    {
        l = rand() % (N - 1);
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
    OP f = {0};

    printf("in synd2\n");

    for (i = 0; i < kk; i++)
    {
        syn[i] = 0;
        s = 0;
        for (j = 0; j < N; j++)
            s = (s + (zz[j] * mat[j][i])) % N;
        syn[i] = s;
    }

    f = setpol(syn, kk);
    printpol(o2v(f));
    printf(" syn=============\n");

    return f;
}

// chen探索
vec chen(vec f)
{
    vec e = {0};
    int i, n, x = 0, count = 0;
    unsigned short z;

    n = deg((f));
    for (x = 0; x < N; x++)
    {
        z = 0;
        for (i = 0; i < n + 1; i++)
        {
            if (f.x[i] > 0)
                z = (unsigned short)((z + (mltn(i, x) * f.x[i])) % N);
        }
        if (z % N == 0 && count < DEG)
        {
            e.x[count] = (unsigned short)x;
            count++;
            printf("change %d\n", (x));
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
    {
        printsage((t.f));
        printf(" ==chen00\n");
        return t;
    }
    t.f = U2[1][0][0];
    printsage((t.f));
    printf("baka\n");
    exit(1);
}

static vec rand_poly(int max_deg)
{
    vec p = {0};
    for (int i = 0; i <= max_deg; i++)
        p.x[i] = (unsigned short)(rand() % N);
    return p;
}

static vec rand_sparse_poly(int max_deg, int w)
{
    vec p = {0};
    int cnt = 0;
    while (cnt < w)
    {
        int idx = rand() % (max_deg + 1);
        if (p.x[idx] == 0)
        {
            p.x[idx] = (unsigned short)((rand() % (N - 1)) + 1);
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
    const int max_deg = N - 1;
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
           vweight(v), wt_total, T, (wt_total <= T) ? "OK" : "WARN");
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

/* 多項式微分 f'(X) mod N */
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

/* 多項式 f(X) を X^trunc で打ち切る */
static vec vtrunc(vec f, int trunc_len)
{
    vec r = {0};
    int limit = (DEG < trunc_len) ? DEG : trunc_len;
    for (int i = 0; i < limit; i++)
        r.x[i] = (unsigned short)(f.x[i] % N);
    return r;
}

/* 点 x における多項式評価 f(x) mod N */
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

/* この符号の正しいForney公式
 *   S_i = sum_j e_j * a_j^i / g(a_j)   (mat[j][i] = a_j^i / g(a_j), a_j=j)
 *   Lambda(z)=prod(1-a_j z) (定数項1に正規化), Omega=S*Lambda mod z^K
 *   e_k = - a_k * g(a_k) * Omega(1/a_k) / Lambda'(1/a_k)
 * 1/g(a_k) は mat[k][0] に入っている (vb[0][k]=1 なので)。
 * lambda は bm.f の相反多項式(根が誤り位置 a_j)なので、
 * bm.f 自体が Lambda(z) の定数倍になる。
 */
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
        long long wk  = mat[a][0] % N; /* 1/g(a) */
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

/* Forney 公式で positions[0..cnt-1] のエラー値を計算して e_est を返す */
static vec forney_estimate(vec lambda, vec omega, const int positions[], int cnt, int negate)
{
    vec e_est = {0};
    vec dlambda = vderiv(lambda);

    for (int k = 0; k < cnt; k++)
    {
        int pos = positions[k];
        unsigned short inv_pos = oinv((unsigned short)(pos % N), N);

        unsigned short num = veval(omega, inv_pos);
        unsigned short den = veval(dlambda, inv_pos);
        if (den == 0)
        {
            printf("  [FORNEY WARN] pos=%d で Lambda'(inv)=0\n", pos);
            continue;
        }

        unsigned short inv_den = oinv(den, N);
        long long val = (long long)num * inv_den % N;
        if (negate)
            val = (N - val) % N;
        e_est.x[pos] = (unsigned short)val;
    }
    return e_est;
}

vec bibun(vec a)
{
    vec b = {0};
    int d = deg(a);
    for (int i = 1; i <= d; i++)
        b.x[i - 1] = (unsigned short)(((long long)a.x[i] * i) % N);
    return b;
}

// 多項式を素体上で評価
int poly_eval(vec p, int d, int x)
{
    long long res = 0;
    long long power = 1;
    for (int i = 0; i <= d; i++)
    {
        res = (res + (long long)p.x[i] * power) % N;
        power = (power * (x % N)) % N;
    }
    return (int)(res % N);
}

// 素体上の逆元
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

/* g[0..t] (g[t]=1), 位置 a_j = j, 誤り値 e[j] → S[0..t-1] = S(x) の係数 */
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


// Forney公式でエラー値を計算（安全版）
int forney_error_value(ymo t, int error_pos, int deg_f)
{
    vec lambda = vrev(t.f);
    int d = deg(lambda);
    if (d <= 0)
        return 0;

    vec L_prime = bibun(lambda);
    int eval_pt = error_pos % N;
    int w = poly_eval(t.h, deg(t.h), eval_pt);
    int l_prime_val = poly_eval(L_prime, (deg_f > 0) ? (deg_f - 1) : 0, eval_pt);
    if (l_prime_val == 0)
        return 0;

    int l_inv = ainv(l_prime_val, N);
    if (l_inv < 0)
        return 0;

    return (int)(((long long)w * l_inv) % N);
}

/* 既知のエラー位置 pos[0..t-1] から、mat とシンドローム s[0..K-1] を満たす値を解く（検算用） */
static int solve_error_values_linear(const int pos[], int t, const unsigned short s[], vec *out_e)
{
    if (t <= 0 || t > K)
        return 0;

    int aug[K][K + 1];
    memset(aug, 0, sizeof(aug));

    for (int row = 0; row < t; row++)
    {
        for (int col = 0; col < t; col++)
            aug[row][col] = (int)(mat[pos[col]][row] % N);
        aug[row][t] = (int)(s[row] % N);
    }

    for (int col = 0; col < t; col++)
    {
        int piv = col;
        while (piv < t && (aug[piv][col] % N) == 0)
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

        int inv_piv = ainv(aug[col][col], N);
        if (inv_piv < 0)
            return 0;

        for (int k = col; k <= t; k++)
            aug[col][k] = (int)(((long long)aug[col][k] * inv_piv) % N);

        for (int row = 0; row < t; row++)
        {
            if (row == col)
                continue;
            int factor = aug[row][col] % N;
            for (int k = col; k <= t; k++)
            {
                long long v = (long long)aug[row][k] - (long long)factor * aug[col][k];
                v %= N;
                if (v < 0)
                    v += N;
                aug[row][k] = (int)v;
            }
        }
    }

    vec e = {0};
    for (int i = 0; i < t; i++)
        e.x[pos[i]] = (unsigned short)(aug[i][t] % N);
    *out_e = e;
    return 1;
}

static void dump_error_vectors(const char *tag, vec err_total, vec e_est, const int positions[], int cnt)
{
    printf("  [%s] eq=%d\n", tag, veq(err_total, e_est));
    for (int k = 0; k < cnt; k++)
    {
        int p = positions[k];
        unsigned short t_val = err_total.x[p];
        unsigned short f_val = e_est.x[p];
        unsigned short diff = (unsigned short)((t_val + N - f_val) % N);
        printf("    pos=%5d : true=%5u  est=%5u  diff=%5u\n", p, t_val, f_val, diff);
    }
}

/* ---- 誤り数の設定 ----
 * 誤り数は「疎多項式の重み」で決まります。
 *   wt(err) <= WX*WR2 + WR1*WY + WE   (x*r2 - r1*y + e の重み上限)
 * これが T を超えると bm_itr が復号できません(T は global-p.h、通常 K/2)。
 * 誤りを増やしたいときは K を増やして T=K/2 を大きくし、
 * かつ下の重みを T 以下になるように設定してください。
 *
 * NERR > 0 のときは HQC 構造を使わず、ちょうど NERR 個の
 * ランダムな誤りを直接注入してデコーダ単体を試します(NERR <= T)。
 */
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

/* ちょうど nerr 個の非零誤り(値は 1..N-1)を注入 */
static vec rand_error_vec(int nerr)
{
    vec p = {0};
    int cnt = 0;
    while (cnt < nerr)
    {
        int idx = 1 + rand() % (N - 1); /* 位置0はロケータに現れないため除外 */
        if (p.x[idx] == 0)
        {
            p.x[idx] = (unsigned short)((rand() % (N - 1)) + 1);
            cnt++;
        }
    }
    return p;
}

void verify_full_decoding(void)
{
    const int max_deg = N - 1;
    vec err_total, u = {0}, v = {0}, y = {0}, e = {0}, expected = {0};

    if (NERR > 0)
    {
        if (NERR > T)
        {
            printf("[3. FULL DECODE] NERR=%d > T=%d: 訂正限界超え。K を増やして T を大きくしてください\n", NERR, T);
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
           veq(err_total, expected), vweight(err_total), T);

    if (vweight(err_total) > T)
    {
        printf("  誤り重み %d > T=%d のため復号不可。重み(WX等)を下げるか K を増やしてください\n",
               vweight(err_total), T);
        return;
    }

    printf("  実際のエラー位置: ");
    for (int i = 0; i < N; i++)
        if (err_total.x[i] != 0)
            printf("%d ", i);
    printf("\n");

    OP syn_pol = synd(err_total.x, K);
    vec syn_vec = o2v(syn_pol);
    ymo bm = bm_itr(syn_vec.x);

    /* synd は多項式の係数を逆順に格納するので元の並びに戻す */
    vec syn_raw = {0};
    for (int i = 0; i < K; i++)
        syn_raw.x[i] = syn_vec.x[K - 1 - i];

    vec lambda = vrev(bm.f);
    vec omega  = vtrunc(vmul(syn_raw, lambda), K);

    int positions[N], cnt = 0;
    for (int i = 0; i < N; i++)
        if (veval(lambda, i) == 0)
            positions[cnt++] = i;

    printf("  見つかった位置数=%d\n", cnt);

    vec e_forney = forney_estimate(lambda, omega, positions, cnt, 0);
    vec e_forney_neg = vsub((vec){0}, e_forney);
    dump_error_vectors("FORNEY", err_total, e_forney, positions, cnt);
    printf("  [FORNEY] eq(e)=%d, eq(-e)=%d\n",
           veq(e_forney, err_total), veq(e_forney_neg, err_total));

    /* 正しいForney (g(a)の重みと a_k 因子、符号を含む) */
    vec e_f2 = forney_goppa(bm.f, syn_raw, positions, cnt);
    dump_error_vectors("FORNEY_GOPPA", err_total, e_f2, positions, cnt);

    /* 線形方程式による検算 (生のシンドロームを使う) */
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

    /* Forney: omega 候補を比較 */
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

/* =====================================================================
 *  Niederreiter型 PKE (f = H_pub * v)
 *
 *  誤りベクトル v (長さ N):
 *    下位 PT_LEN 個  : 位置 1 .. PT_LEN          ← 平文 (1シンボル=1バイト)
 *    上位 RND_LEN 個 : 位置 N-RND_LEN .. N-1     ← ランダム値 (1..N-1)
 *    NOISE 個        : 中間領域のランダムな位置   ← ランダム値 (1..N-1)
 *  ※ 位置0は Lambda(z)=prod(1-a z) に現れず復号できないので使わない。
 *
 *  公開鍵 : H_pub = S * H   (H は Goppa/GRS 型の K x N 検査行列, S はランダム正則)
 *  秘密鍵 : S^-1 と H の構造 (global の mat。mat[j][0] = 1/g(j))
 *  暗号文 : f = H_pub * v   (K シンボル)
 *  復号   : S^-1 f = H v → BM → Chien探索 → Forney → v → 平文
 *
 *  条件: PT_LEN + RND_LEN + NOISE <= T (= K/2)
 * ===================================================================== */
#ifndef PT_LEN
#define PT_LEN 64
#endif
#ifndef RND_LEN
#define RND_LEN 64
#endif
#ifndef NOISE
#define NOISE 8
#endif
#if (PT_LEN + RND_LEN + NOISE) > T
#error "PT_LEN+RND_LEN+NOISE must be <= T (=K/2). Increase K in global-p.h"
#endif

static unsigned short Hpub[N][K];   /* 公開鍵 */
static unsigned short Sinv[K][K];   /* 秘密鍵(スクランブルの逆) */

/* 乱数: /dev/urandom (取れなければ rand() で代用) */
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

/* K x K 行列の mod N 逆行列。正則でなければ 0 */
static int mat_inv_mod(unsigned short A[K][K], unsigned short Ai[K][K])
{
    static int w[K][2 * K];
    for (int i = 0; i < K; i++)
        for (int j = 0; j < K; j++)
        {
            w[i][j] = A[i][j];
            w[i][K + j] = (i == j);
        }
    for (int c = 0; c < K; c++)
    {
        int p = c;
        while (p < K && w[p][c] == 0)
            p++;
        if (p == K)
            return 0;
        if (p != c)
            for (int k = 0; k < 2 * K; k++)
            {
                int t = w[c][k]; w[c][k] = w[p][k]; w[p][k] = t;
            }
        int iv = ainv(w[c][c], N);
        for (int k = 0; k < 2 * K; k++)
            w[c][k] = (int)((long long)w[c][k] * iv % N);
        for (int r = 0; r < K; r++)
        {
            if (r == c || w[r][c] == 0)
                continue;
            long long f = N - w[r][c];
            for (int k = c; k < 2 * K; k++)
                w[r][k] = (int)((w[r][k] + f * w[c][k]) % N);
        }
    }
    for (int i = 0; i < K; i++)
        for (int j = 0; j < K; j++)
            Ai[i][j] = (unsigned short)w[i][K + j];
    return 1;
}

static void pke_keygen(void)
{
    static unsigned short S[K][K];
    static unsigned short tr[N];

    /* 1. g(a)!=0 (全a) となる Goppa 多項式 → mat[j][i] = j^i / g(j) */
    for (;;)
    {
        OP w = mkpol();
        int ok = 1;
        for (int j = 0; j < N; j++)
        {
            unsigned short t = trace(w, (unsigned short)j);
            if (t == 0) { ok = 0; break; }
            tr[j] = (unsigned short)ainv(t, N);
        }
        if (ok)
            break;
    }
    for (int j = 0; j < N; j++)
    {
        unsigned long long p = 1;
        for (int i = 0; i < K; i++)
        {
            mat[j][i] = (unsigned short)(p * tr[j] % N);
            p = p * (unsigned long long)j % N;
        }
    }

    /* 2. ランダム正則 S */
    do
    {
        for (int i = 0; i < K; i++)
            for (int j = 0; j < K; j++)
                S[i][j] = (unsigned short)rnd_range(N);
    } while (!mat_inv_mod(S, Sinv));

    /* 3. 公開鍵 H_pub[j][i] = sum_l S[i][l] * mat[j][l] */
    for (int j = 0; j < N; j++)
        for (int i = 0; i < K; i++)
        {
            unsigned long long acc = 0;
            for (int l = 0; l < K; l++)
                acc += (unsigned long long)S[i][l] * mat[j][l];
            Hpub[j][i] = (unsigned short)(acc % N);
        }
}

/* v の非零成分から公開鍵で f を作る */
static void pke_syndrome_pub(const vec *v, unsigned short f[K])
{
    unsigned long long acc[K] = {0};
    for (int j = 0; j < N; j++)
    {
        unsigned short vj = v->x[j] % N;
        if (vj == 0)
            continue;
        for (int i = 0; i < K; i++)
            acc[i] += (unsigned long long)vj * Hpub[j][i];
    }
    for (int i = 0; i < K; i++)
        f[i] = (unsigned short)(acc[i] % N);
}

static void pke_encrypt(const unsigned char pt[PT_LEN], unsigned short f[K])
{
    vec v = {0};
    int i;

    for (i = 0; i < PT_LEN; i++)                       /* 下位: 平文 */
        v.x[1 + i] = pt[i];
    for (i = 0; i < RND_LEN; i++)                      /* 上位: ランダム */
        v.x[N - RND_LEN + i] = (unsigned short)(1 + rnd_range(N - 1));
    for (int c = 0; c < NOISE;)                        /* 中間: ランダム位置 */
    {
        int p = PT_LEN + 1 + rnd_range(N - RND_LEN - PT_LEN - 1);
        if (v.x[p] == 0)
        {
            v.x[p] = (unsigned short)(1 + rnd_range(N - 1));
            c++;
        }
    }
    pke_syndrome_pub(&v, f);
}

/* 成功 1 / 失敗 0 */
static int pke_decrypt(const unsigned short f[K], unsigned char pt[PT_LEN])
{
    vec raw = {0}, sv = {0};

    for (int i = 0; i < K; i++)
    {
        unsigned long long acc = 0;
        for (int l = 0; l < K; l++)
            acc += (unsigned long long)Sinv[i][l] * f[l];
        unsigned short s = (unsigned short)(acc % N);
        raw.x[i] = s;               /* S_i = sum_j e_j a_j^i / g(a_j) */
        sv.x[K - 1 - i] = s;        /* bm_itr は逆順で受け取る */
    }
    if (vis_zero(raw))
    {
        memset(pt, 0, PT_LEN);
        return 1;
    }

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

    /* 検証: 復元した v から公開鍵で f を作り直して一致するか */
    unsigned short f2[K];
    pke_syndrome_pub(&e, f2);
    if (memcmp(f, f2, sizeof(f2)) != 0)
    {
        printf("  [DECRYPT] 再暗号化チェック不一致 : 復号失敗\n");
        return 0;
    }
    for (int i = 0; i < PT_LEN; i++)
    {
        if (e.x[1 + i] > 255)
            return 0;
        pt[i] = (unsigned char)e.x[1 + i];
    }
    return 1;
}

/* 秘密鍵なしの攻撃デモ: 誤りの「位置」(下位PT_LEN+上位RND_LEN)が固定で公開されているため、
 * 公開鍵だけで連立一次方程式として解けるか試す (NOISE=0 なら解ける) */
static void known_support_attack(const unsigned short f[K], const unsigned char pt[PT_LEN])
{
    enum { NU = PT_LEN + RND_LEN };
    static int A[K][NU + 1];
    int pos[NU], pivcol[NU], rk = 0;

    for (int c = 0; c < PT_LEN; c++)  pos[c] = 1 + c;
    for (int c = 0; c < RND_LEN; c++) pos[PT_LEN + c] = N - RND_LEN + c;
    for (int r = 0; r < K; r++)
    {
        for (int c = 0; c < NU; c++)
            A[r][c] = Hpub[pos[c]][r];
        A[r][NU] = f[r];
    }
    for (int col = 0; col < NU; col++)
    {
        int p = rk;
        while (p < K && A[p][col] == 0)
            p++;
        if (p == K)
            continue;
        if (p != rk)
            for (int k = 0; k <= NU; k++)
            {
                int t = A[rk][k]; A[rk][k] = A[p][k]; A[p][k] = t;
            }
        int iv = ainv(A[rk][col], N);
        for (int k = col; k <= NU; k++)
            A[rk][k] = (int)((long long)A[rk][k] * iv % N);
        for (int r = 0; r < K; r++)
        {
            if (r == rk || A[r][col] == 0)
                continue;
            long long fct = N - A[r][col];
            for (int k = col; k <= NU; k++)
                A[r][k] = (int)((A[r][k] + fct * A[rk][k]) % N);
        }
        pivcol[rk++] = col;
    }
    for (int r = rk; r < K; r++)
        if (A[r][NU] != 0)
        {
            printf("[ATTACK] 固定位置だけの連立方程式は矛盾 (NOISE=%d の未知の位置が邪魔をしている)\n", NOISE);
            return;
        }
    if (rk < NU)
    {
        printf("[ATTACK] 解が一意に定まらない (rank=%d < %d)\n", rk, NU);
        return;
    }
    int hit = 1;
    for (int r = 0; r < NU; r++)
        if (pivcol[r] < PT_LEN && A[r][NU] != pt[pivcol[r]])
            hit = 0;
    printf("[ATTACK] 公開鍵だけで平文を復元: %s\n", hit ? "成功 (この設定は安全でない)" : "失敗");
}

int main(int argc, char **argv)
{
    srand(rnd32());

    if (argc > 1 && strcmp(argv[1], "--verify") == 0)
    {
        verify_puzzle_identity();
        verify_low_weight_decoding();
        vv(K);
        verify_full_decoding();
        return 0;
    }

    unsigned char pt[PT_LEN] = {0}, dec[PT_LEN] = {0};
    const char *msg = (argc > 1) ? argv[1] : "Hello, Niederreiter PKE!";
    size_t ml = strlen(msg);
    memcpy(pt, msg, ml > PT_LEN ? PT_LEN : ml);

    printf("N=%d K=%d T=%d  PT_LEN=%d RND_LEN=%d NOISE=%d\n", N, K, T, PT_LEN, RND_LEN, NOISE);
    pke_keygen();
    printf("[KEYGEN] done\n");

    unsigned short f[K];
    pke_encrypt(pt, f);
    printf("[ENC] ciphertext = %d symbols (mod %d)\n", K, N);

    known_support_attack(f, pt);

    int ok = pke_decrypt(f, dec);
    printf("[DEC] %s : \"%.*s\"\n", ok ? "OK" : "FAIL", PT_LEN, dec);
    printf("[CHECK] plaintext match = %d\n", ok && memcmp(pt, dec, PT_LEN) == 0);
    return 0;
}
