/*
 * ag_listdec.c : C_ab (Miura) 曲線の一点AG符号 over GF(4096) と
 *                Guruswami-Sudan 型リスト復号 (Kötter型逐次補間)
 *
 * 曲線:  f(x,y) = x^b + y^a + sum_q TC[q] * x^TI[q] * y^TJ[q] = 0
 *        (a*TI + b*TJ < a*b, TJ < a)       gcd(a,b)=1
 *        極 P_inf での位数  rho(x)=a, rho(y)=b。基底 x^i y^j (j<a), 重み a*i+b*j は互いに異なる。
 * 符号:  C = { (phi(P_1),...,phi(P_n)) : phi in L(m P_inf) },  P_i は有理点(アフィン)
 *        k = #{ w in <a,b> : w <= m },  最小距離 >= n - m
 * 復号:  1) Kötter型補間: Q(z)=sum_t Q_t z^t,  Q_t in L((Delta - t m) P_inf)、
 *           各 (P_j, r_j) の局所Hasse条件を逐次追加し、最小先頭項のpivotで基底を更新
 *        2) 根探索: Q(phi)=0, phi in L(m P_inf) を、極での最高重みから1係数ずつ決める
 *           (最高重みの打ち消し条件 = c についての低次方程式、GF(4096)なので全探索で解く)
 *        一致数 A が s*A > Delta を満たせば真の符号語は必ずリストに入る。
 *
 * build:  gcc -O2 -march=native -fopenmp -o ag_listdec ag_listdec.c
 * 例:     ./ag_listdec --herm 4 --len 200 --k 50 --s 2 --l 3 --trials 5
 *         ./ag_listdec --herm 4 --len 200 --k 50 --auto
 *         ./ag_listdec --ab 3 4 --term 1 0 1 --len 150 --k 30 --s 2 --l 3
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <limits.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif

/* ---------------------------------------------------------------- GF(4096) */
typedef uint16_t gf;
#define GFQ 4096
#define QM1 4095
static gf gexp[2 * QM1 + 2];
static int glog[GFQ];

static void gf_init(void)
{
    unsigned x = 1;
    for (int i = 0; i < QM1; i++) {
        gexp[i] = (gf)x;
        glog[x] = i;
        x <<= 1;
        if (x & GFQ) x ^= 0x1053; /* x^12 + x^6 + x^4 + x + 1 */
    }
    if (x != 1) { fprintf(stderr, "既約多項式が原始的ではありません\n"); exit(1); }
    for (int i = QM1; i < 2 * QM1 + 2; i++) gexp[i] = gexp[i - QM1];
    glog[0] = -1;
}
static inline gf gmul(gf a, gf b) { return (a && b) ? gexp[glog[a] + glog[b]] : 0; }
static inline gf ginv(gf a) { return gexp[QM1 - glog[a]]; }
static gf gpow(gf a, long e)
{
    if (e == 0) return 1;
    if (a == 0) return 0;
    return gexp[(int)(((long)glog[a] * (e % QM1)) % QM1)];
}

/* ------------------------------------------------------------------ 乱数 */
static uint64_t rs_[4];
static uint64_t splitmix(uint64_t *x)
{
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static inline uint64_t rotl64(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static uint64_t rnd64(void)
{
    uint64_t r = rotl64(rs_[1] * 5, 7) * 9, t = rs_[1] << 17;
    rs_[2] ^= rs_[0]; rs_[3] ^= rs_[1]; rs_[1] ^= rs_[2]; rs_[0] ^= rs_[3];
    rs_[2] ^= t; rs_[3] = rotl64(rs_[3], 45);
    return r;
}
static void rseed(uint64_t s) { for (int i = 0; i < 4; i++) rs_[i] = splitmix(&s); }

/* ------------------------------------------------------------------ 曲線 */
#define MAXT 16
static int CA, CB, NT;
static int TI[MAXT], TJ[MAXT];
static gf TC[MAXT];

#define WLIM 60000
static int wi[WLIM], wj[WLIM], cntS[WLIM];
static unsigned char inS[WLIM];
static int genus_;

static int gcd(int a, int b) { return b ? gcd(b, a % b) : a; }

static void build_semigroup(void)
{
    memset(inS, 0, sizeof inS);
    for (int j = 0; j < CA; j++)
        for (int i = 0; CA * i + CB * j < WLIM; i++) {
            int w = CA * i + CB * j;
            inS[w] = 1; wi[w] = i; wj[w] = j;
        }
    int c = 0;
    for (int w = 0; w < WLIM; w++) { c += inS[w]; cntS[w] = c; }
    genus_ = 0;
    for (int w = 0; w < (CA - 1) * (CB - 1); w++) if (!inS[w]) genus_++;
}

static gf fy_at(gf x, gf y)
{
    gf r = 0;
    if (CA & 1) r ^= gpow(y, CA - 1);
    for (int q = 0; q < NT; q++)
        if (TJ[q] & 1) r ^= gmul(TC[q], gmul(gpow(x, TI[q]), gpow(y, TJ[q] - 1)));
    return r;
}
static gf fx_at(gf x, gf y)
{
    gf r = 0;
    if (CB & 1) r ^= gpow(x, CB - 1);
    for (int q = 0; q < NT; q++)
        if (TI[q] & 1) r ^= gmul(TC[q], gmul(gpow(x, TI[q] - 1), gpow(y, TJ[q])));
    return r;
}

/* 有理点の列挙 (全 (x,y) を総当たり)。特異点は除く */
static gf *PX, *PY;
static int NP, NSING;

static void enum_points(void)
{
    static gf XB[GFQ], YA[GFQ], XT[MAXT][GFQ], YT[MAXT][GFQ];
    for (int v = 0; v < GFQ; v++) {
        XB[v] = gpow((gf)v, CB); YA[v] = gpow((gf)v, CA);
        for (int q = 0; q < NT; q++) { XT[q][v] = gpow((gf)v, TI[q]); YT[q][v] = gpow((gf)v, TJ[q]); }
    }
    int cap = 1 << 16;
    PX = malloc(cap * sizeof(gf)); PY = malloc(cap * sizeof(gf));
    NP = 0; NSING = 0;
    for (int x = 0; x < GFQ; x++)
        for (int y = 0; y < GFQ; y++) {
            gf v = XB[x] ^ YA[y];
            for (int q = 0; q < NT; q++) v ^= gmul(TC[q], gmul(XT[q][x], YT[q][y]));
            if (v) continue;
            if (!fx_at((gf)x, (gf)y) && !fy_at((gf)x, (gf)y)) { NSING++; continue; }
            if (NP == cap) { cap *= 2; PX = realloc(PX, cap * sizeof(gf)); PY = realloc(PY, cap * sizeof(gf)); }
            PX[NP] = (gf)x; PY[NP] = (gf)y; NP++;
        }
}

/* ------------------------------------------------- 局所展開 (べき級数 mod t^s) */
#define MAXS 6
typedef struct { gf c[MAXS]; } Ser;

static void ser_mul(const Ser *A, const Ser *B, Ser *C, int s)
{
    Ser T; memset(&T, 0, sizeof T);
    for (int i = 0; i < s; i++) if (A->c[i])
        for (int j = 0; i + j < s; j++) T.c[i + j] ^= gmul(A->c[i], B->c[j]);
    *C = T;
}
static void ser_pow(const Ser *A, int e, Ser *R, int s)
{
    Ser r, b = *A; memset(&r, 0, sizeof r); r.c[0] = 1;
    while (e > 0) {
        if (e & 1) ser_mul(&r, &b, &r, s);
        e >>= 1;
        if (e) ser_mul(&b, &b, &b, s);
    }
    *R = r;
}
static void eval_f(const Ser *X, const Ser *Y, int s, Ser *F)
{
    Ser t1, t2, t3; memset(F, 0, sizeof *F);
    ser_pow(X, CB, &t1, s); ser_pow(Y, CA, &t2, s);
    for (int k = 0; k < s; k++) F->c[k] ^= t1.c[k] ^ t2.c[k];
    for (int q = 0; q < NT; q++) {
        ser_pow(X, TI[q], &t1, s); ser_pow(Y, TJ[q], &t2, s); ser_mul(&t1, &t2, &t3, s);
        for (int k = 0; k < s; k++) F->c[k] ^= gmul(TC[q], t3.c[k]);
    }
}
/* 戻り値: 0 = x-al が局所パラメータ, 1 = y-be が局所パラメータ, -1 = 特異 */
static int local_series(gf al, gf be, int s, Ser *X, Ser *Y)
{
    gf fy = fy_at(al, be), fx = fx_at(al, be);
    memset(X, 0, sizeof *X); memset(Y, 0, sizeof *Y);
    X->c[0] = al; Y->c[0] = be;
    if (fy) {
        gf iv = ginv(fy);
        if (s > 1) X->c[1] = 1;
        for (int k = 1; k < s; k++) { Ser F; eval_f(X, Y, s, &F); Y->c[k] = gmul(F.c[k], iv); }
        return 0;
    }
    if (fx) {
        gf iv = ginv(fx);
        if (s > 1) Y->c[1] = 1;
        for (int k = 1; k < s; k++) { Ser F; eval_f(X, Y, s, &F); X->c[k] = gmul(F.c[k], iv); }
        return 1;
    }
    return -1;
}

/* --------------------------------------------- 環 R = F[x,y]/(f) の元 (重み添字) */
static int EW;                 /* 配列長 */
static gf *T1, *T2;            /* 作業領域 */

static void die_overflow(void) { fprintf(stderr, "内部エラー: 重み配列の溢れ\n"); exit(2); }
static gf *enew(void) { gf *p = calloc(EW, sizeof(gf)); if (!p) { fprintf(stderr, "メモリ不足\n"); exit(2); } return p; }

static void ymul(const gf *src, gf *dst)
{
    memset(dst, 0, EW * sizeof(gf));
    for (int w = 0; w < EW; w++) {
        gf c = src[w];
        if (!c) continue;
        int i = wi[w], j = wj[w];
        if (j < CA - 1) {
            int nw = w + CB; if (nw >= EW) die_overflow();
            dst[nw] ^= c;
        } else {
            int nw = CA * (i + CB); if (nw >= EW) die_overflow();
            dst[nw] ^= c;
            for (int q = 0; q < NT; q++) {
                int n2 = CA * (i + TI[q]) + CB * TJ[q];
                if (n2 >= EW) die_overflow();
                dst[n2] ^= gmul(c, TC[q]);
            }
        }
    }
}
/* dst += coef * x^i y^j * src */
static void mono_acc(gf *dst, const gf *src, int i, int j, gf coef)
{
    memcpy(T1, src, EW * sizeof(gf));
    for (int k = 0; k < j; k++) { ymul(T1, T2); gf *t = T1; T1 = T2; T2 = t; }
    int sh = CA * i;
    for (int w = 0; w < EW; w++) if (T1[w]) {
        if (w + sh >= EW) die_overflow();
        dst[w + sh] ^= gmul(coef, T1[w]);
    }
}
static int topw(const gf *A) { for (int w = EW - 1; w >= 0; w--) if (A[w]) return w; return -1; }

/* Q(z) -> Q(z + h),  h = c x^i y^j  (Horner 型 Taylor シフト) */
static void taylor(gf **Q, int l, int i, int j, gf c)
{
    for (int k = 0; k < l; k++)
        for (int jj = l - 1; jj >= k; jj--) mono_acc(Q[jj], Q[jj + 1], i, j, c);
}

/* ------------------------------------------------------------ 符号の構成 */
static int n_, m_, k_;
static int *sg;      /* 符号に使う重み (S の元で <= m) */
static gf *ev;       /* ev[idx*n + p] = phi_{sg[idx]}(P_p) */

static void build_code(void)
{
    k_ = cntS[m_];
    sg = malloc(k_ * sizeof(int));
    int c = 0;
    for (int w = 0; w <= m_; w++) if (inS[w]) sg[c++] = w;
    ev = malloc((size_t)k_ * n_ * sizeof(gf));
    int imax = m_ / CA + 1;
    for (int p = 0; p < n_; p++) {
        gf *xp = malloc((imax + 1) * sizeof(gf)), yp[256];
        xp[0] = 1; for (int i = 1; i <= imax; i++) xp[i] = gmul(xp[i - 1], PX[p]);
        yp[0] = 1; for (int j = 1; j < CA; j++) yp[j] = gmul(yp[j - 1], PY[p]);
        for (int idx = 0; idx < k_; idx++) ev[(size_t)idx * n_ + p] = gmul(xp[wi[sg[idx]]], yp[wj[sg[idx]]]);
        free(xp);
    }
}

/* ----------------------------------------------------------- パラメータ計算 */
static long ncols_for(int l, int Delta)
{
    long N = 0;
    for (int t = 0; t <= l; t++) { int lim = Delta - t * m_; if (lim < 0) break; N += cntS[lim]; }
    return N;
}
static int find_delta(int s, int l)
{
    long conds = (long)n_ * s * (s + 1) / 2;
    for (int D = 0; D < WLIM; D++) if (ncols_for(l, D) > conds) return D;
    return -1;
}

/* ------------------------------------------------------------------ 補間 */
typedef struct { int t, w; } Col;
static int colcmp(const void *A, const void *B)
{
    const Col *a = A, *b = B;
    int da = a->w + a->t * m_, db = b->w + b->t * m_;
    if (da != db) return da - db;
    return a->t - b->t;
}

static Ser *PSX, *PSY;   /* 各点の局所展開 */

/*
 * Kötter-style incremental interpolation.
 *
 * The monomials x^i y^j z^t are ordered by pole weight
 *     wt(x^i y^j z^t) = a*i + b*j + t*m.
 * A basis of the current interpolation-constraint kernel is maintained.
 * For each Hasse/local-series constraint, compute its discrepancy on
 * every basis element, choose the discrepant basis element with the
 * smallest leading monomial, and eliminate that discrepancy from the
 * other basis elements.  This is the Kötter pivot/update pattern.
 *
 * This is not the RS-specific Gao algorithm.  It is a Kötter-style
 * interpolation stage for the C_ab coordinate ring used by this file.
 */
typedef struct { int col; gf val; } SparseTerm;
typedef struct { SparseTerm *a; size_t n, cap; } SparseVec;

static void sv_free(SparseVec *v)
{
    free(v->a); v->a = NULL; v->n = v->cap = 0;
}
static int sv_set_unit(SparseVec *v, int col)
{
    v->a = malloc(sizeof(SparseTerm));
    if (!v->a) return -1;
    v->a[0].col = col; v->a[0].val = 1; v->n = v->cap = 1;
    return 0;
}
static int sv_add_scaled(SparseVec *dst, const SparseVec *src, gf factor)
{
    if (!factor || !src->n) return 0;
    if (src->n > SIZE_MAX - dst->n) return -1;
    size_t maxn = dst->n + src->n;
    SparseTerm *out = malloc(maxn * sizeof(*out));
    if (!out) return -1;
    size_t i = 0, j = 0, k = 0;
    while (i < dst->n || j < src->n) {
        if (j == src->n || (i < dst->n && dst->a[i].col < src->a[j].col)) {
            out[k++] = dst->a[i++];
        } else if (i == dst->n || src->a[j].col < dst->a[i].col) {
            gf x = gmul(factor, src->a[j].val);
            if (x) { out[k].col = src->a[j].col; out[k++].val = x; }
            j++;
        } else {
            gf x = dst->a[i].val ^ gmul(factor, src->a[j].val);
            if (x) { out[k].col = dst->a[i].col; out[k++].val = x; }
            i++; j++;
        }
    }
    free(dst->a); dst->a = out; dst->n = k; dst->cap = maxn;
    return 0;
}
static gf sv_dot_dense(const SparseVec *v, const gf *row)
{
    gf d = 0;
    for (size_t i = 0; i < v->n; i++) {
        gf x = row[v->a[i].col];
        if (x) d ^= gmul(x, v->a[i].val);
    }
    return d;
}
static int sv_lead(const SparseVec *v)
{
    return v->n ? v->a[v->n - 1].col : -1;
}

/*
 * Sparse Kötter interpolation.  Each kernel-basis polynomial is stored as
 * a sorted sparse list of nonzero monomial coefficients.  In particular,
 * there is no N-by-N coefficient matrix: initial storage is O(N), and
 * subsequent storage follows the actual support of the updated polynomials.
 */
static int interpolate(int s, int l, int Delta, const gf *recv, gf **Q, long *rank_out)
{
    long cap = ncols_for(l, Delta);
    if (cap <= 0 || cap > 2000000) {
        fprintf(stderr, "Kötter列数が上限外です: %ld (上限 2000000)\n", cap);
        return -1;
    }
    int ncol = 0;
    Col *cols = malloc(((size_t)cap + 1) * sizeof(Col));
    if (!cols) { fprintf(stderr, "メモリ不足 (Kötter columns)\n"); return -1; }
    for (int t = 0; t <= l; t++) {
        int lim = Delta - t * m_;
        if (lim < 0) break;
        for (int w = 0; w <= lim; w++)
            if (inS[w]) { cols[ncol].t = t; cols[ncol].w = w; ncol++; }
    }
    qsort(cols, (size_t)ncol, sizeof(Col), colcmp);
    size_t N = (size_t)ncol;
    if (!N) { free(cols); return -1; }

    SparseVec *B = calloc(N, sizeof(*B));
    gf *disc = malloc(N * sizeof(gf));
    gf *row = malloc(N * sizeof(gf));
    if (!B || !disc || !row) {
        fprintf(stderr, "メモリ不足 (sparse Kötter basis)\n");
        free(B); free(disc); free(row); free(cols); return -1;
    }
    for (size_t j = 0; j < N; j++) {
        if (sv_set_unit(&B[j], (int)j) < 0) {
            fprintf(stderr, "メモリ不足 (sparse basis init)\n");
            for (size_t z = 0; z < j; z++) sv_free(&B[z]);
            free(B); free(disc); free(row); free(cols); return -1;
        }
    }

    size_t nb = N;
    long rank = 0;
    int imax = Delta / CA + 1;
    for (int p = 0; p < n_; p++) {
        Ser *Xp = malloc((size_t)(imax + 1) * sizeof(Ser));
        Ser *Yp = malloc((size_t)CA * sizeof(Ser));
        Ser *Z = calloc((size_t)Delta + 1, sizeof(Ser));
        if (!Xp || !Yp || !Z) {
            fprintf(stderr, "メモリ不足 (局所展開)\n");
            free(Xp); free(Yp); free(Z);
            for (size_t z = 0; z < nb; z++) sv_free(&B[z]);
            free(B); free(disc); free(row); free(cols); return -1;
        }
        memset(&Xp[0], 0, sizeof(Ser)); Xp[0].c[0] = 1;
        for (int i = 1; i <= imax; i++) ser_mul(&Xp[i - 1], &PSX[p], &Xp[i], s);
        memset(&Yp[0], 0, (size_t)CA * sizeof(Ser)); Yp[0].c[0] = 1;
        for (int j = 1; j < CA; j++) ser_mul(&Yp[j - 1], &PSY[p], &Yp[j], s);
        for (int w = 0; w <= Delta; w++)
            if (inS[w]) ser_mul(&Xp[wi[w]], &Yp[wj[w]], &Z[w], s);
        gf rp[32]; rp[0] = 1;
        for (int t = 1; t <= l; t++) rp[t] = gmul(rp[t - 1], recv[p]);

        for (int u = 0; u < s; u++) for (int e = 0; e < s - u; e++) {
            for (size_t c = 0; c < N; c++) {
                int t = cols[c].t, w = cols[c].w;
                row[c] = ((u & t) == u) ? gmul(rp[t - u], Z[w].c[e]) : 0;
            }
            size_t pivot = nb;
            int pivot_lead = INT_MAX;
            for (size_t j = 0; j < nb; j++) {
                disc[j] = sv_dot_dense(&B[j], row);
                if (disc[j]) {
                    int lc = sv_lead(&B[j]);
                    if (lc >= 0 && lc < pivot_lead) { pivot = j; pivot_lead = lc; }
                }
            }
            if (pivot == nb) continue;
            gf dp_inv = ginv(disc[pivot]);
            const SparseVec *bp = &B[pivot];
            for (size_t j = 0; j < nb; j++) {
                if (j == pivot || !disc[j]) continue;
                gf factor = gmul(disc[j], dp_inv);
                if (sv_add_scaled(&B[j], bp, factor) < 0) {
                    fprintf(stderr, "メモリ不足 (sparse Kötter update)\n");
                    free(Xp); free(Yp); free(Z);
                    for (size_t z = 0; z < nb; z++) sv_free(&B[z]);
                    free(B); free(disc); free(row); free(cols); return -1;
                }
            }
            sv_free(&B[pivot]);
            nb--;
            if (pivot != nb) { B[pivot] = B[nb]; memset(&B[nb], 0, sizeof(B[nb])); }
            rank++;
        }
        free(Xp); free(Yp); free(Z);
    }
    *rank_out = rank;
    if (!nb) {
        fprintf(stderr, "補間条件の核が空です\n");
        free(B); free(disc); free(row); free(cols); return -1;
    }
    size_t best = 0;
    int best_lead = sv_lead(&B[0]);
    for (size_t j = 1; j < nb; j++) {
        int lc = sv_lead(&B[j]);
        if (lc >= 0 && (best_lead < 0 || lc < best_lead)) { best = j; best_lead = lc; }
    }
    for (int t = 0; t <= l; t++) memset(Q[t], 0, EW * sizeof(gf));
    for (size_t z = 0; z < B[best].n; z++) {
        int c = B[best].a[z].col;
        Q[cols[c].t][cols[c].w] = B[best].a[z].val;
    }
    for (size_t z = 0; z < nb; z++) sv_free(&B[z]);
    free(B); free(disc); free(row); free(cols);
    return 0;
}

/* ------------------------------------------------------------- 根探索 */
#define MAXL 16
#define MAXCAND 4096
static int Lg;
static gf *acc;
static gf *cand[MAXCAND];
static int ncand;
static long nodes;
static const long NODE_LIMIT = 4000000;

static int is_zero(const gf *A) { for (int w = 0; w < EW; w++) if (A[w]) return 0; return 1; }

static void rec(gf **Q, int bound)
{
    nodes++;
    if (nodes > NODE_LIMIT) return;
    if (is_zero(Q[0]) && ncand < MAXCAND) {
        cand[ncand] = malloc((m_ + 1) * sizeof(gf));
        memcpy(cand[ncand], acc, (m_ + 1) * sizeof(gf));
        ncand++;
    }
    int d[MAXL + 1];
    for (int t = 0; t <= Lg; t++) d[t] = topw(Q[t]);
    int cw[MAXL * MAXL], ncw = 0;
    for (int t1 = 0; t1 <= Lg; t1++) if (d[t1] >= 0)
        for (int t2 = t1 + 1; t2 <= Lg; t2++) if (d[t2] >= 0) {
            int num = d[t1] - d[t2], den = t2 - t1;
            if (num < 0 || num % den) continue;
            int w = num / den;
            if (w > bound || !inS[w]) continue;
            int dup = 0;
            for (int q = 0; q < ncw; q++) if (cw[q] == w) dup = 1;
            if (!dup) cw[ncw++] = w;
        }
    for (int q = 0; q < ncw; q++) {
        int w = cw[q];
        int D = -1;
        for (int t = 0; t <= Lg; t++) if (d[t] >= 0 && d[t] + t * w > D) D = d[t] + t * w;
        int Tt[MAXL + 1], nT = 0; int ll[MAXL + 1];
        for (int t = 0; t <= Lg; t++) if (d[t] >= 0 && d[t] + t * w == D) { Tt[nT] = t; ll[nT] = glog[Q[t][d[t]]]; nT++; }
        if (nT < 2) continue;
        for (int c = 1; c < GFQ; c++) {
            int lc = glog[c]; gf sum = 0;
            for (int k = 0; k < nT; k++) sum ^= gexp[ll[k] + (Tt[k] * lc) % QM1];
            if (sum) continue;
            gf *Q2[MAXL + 1];
            for (int t = 0; t <= Lg; t++) { Q2[t] = enew(); memcpy(Q2[t], Q[t], EW * sizeof(gf)); }
            taylor(Q2, Lg, wi[w], wj[w], (gf)c);
            acc[w] = (gf)c;
            rec(Q2, w - 1);
            acc[w] = 0;
            for (int t = 0; t <= Lg; t++) free(Q2[t]);
        }
    }
}

/* ------------------------------------------------------------ 候補の評価 */
static int agreement(const gf *phi, const gf *recv)
{
    int A = 0;
    for (int p = 0; p < n_; p++) {
        gf v = 0;
        for (int idx = 0; idx < k_; idx++) { gf c = phi[sg[idx]]; if (c) v ^= gmul(c, ev[(size_t)idx * n_ + p]); }
        if (v == recv[p]) A++;
    }
    return A;
}

typedef struct { int err; int idx; } Ord;
static int ordcmp(const void *a, const void *b) { return ((const Ord *)a)->err - ((const Ord *)b)->err; }

/* ------------------------------------------------------------------ main */
static void usage(void)
{
    puts("使い方: ag_listdec [オプション]\n"
         "  曲線:  --herm Q            y^Q + y = x^(Q+1)  (Q は2のべき, 既定 4)\n"
         "         --ab A B --term I J C   f = x^B + y^A + sum C x^I y^J (C は 0..4095, 複数指定可)\n"
         "  符号:  --len N  --k K | --m M   (既定 N=200, K=N/4)\n"
         "  復号:  --s S --l L         重複度と z の次数(リスト長上限)  (既定 2,3)\n"
         "         --unique            s=1,l=1 (一意復号相当)\n"
         "         --auto [SMAX LMAX]  (s,l) を探索して訂正半径が最大のものを使う\n"
         "         --maxrows R         --auto での行数上限 (既定 3000)\n"
         "  試行:  --errors E  --binary(誤り値を1に)  --trials T  --seed X  --verbose");
}

int main(int argc, char **argv)
{
    gf_init();
    int herm = 4, custom = 0, nlen = 200, mm = -1, kk = -1, errs = -1, S = 2, L = 3, trials = 1;
    int binary = 0, autoflag = 0, verbose = 0, SM = 4, LM = 8; long maxrows = 3000;
    uint64_t seed = 1;
    CA = CB = 0; NT = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--herm") && i + 1 < argc) herm = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--ab") && i + 2 < argc) { CA = atoi(argv[++i]); CB = atoi(argv[++i]); custom = 1; }
        else if (!strcmp(argv[i], "--term") && i + 3 < argc) {
            if (NT >= MAXT) { fprintf(stderr, "項が多すぎます\n"); return 1; }
            TI[NT] = atoi(argv[++i]); TJ[NT] = atoi(argv[++i]); TC[NT] = (gf)(atoi(argv[++i]) & 4095); NT++;
        }
        else if (!strcmp(argv[i], "--len") && i + 1 < argc) nlen = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--k") && i + 1 < argc) kk = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--m") && i + 1 < argc) mm = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--s") && i + 1 < argc) S = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--l") && i + 1 < argc) L = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--unique")) { S = 1; L = 1; }
        else if (!strcmp(argv[i], "--auto")) {
            autoflag = 1;
            if (i + 2 < argc && argv[i + 1][0] != '-' && argv[i + 2][0] != '-') { SM = atoi(argv[++i]); LM = atoi(argv[++i]); }
        }
        else if (!strcmp(argv[i], "--maxrows") && i + 1 < argc) maxrows = atol(argv[++i]);
        else if (!strcmp(argv[i], "--errors") && i + 1 < argc) errs = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--binary")) binary = 1;
        else if (!strcmp(argv[i], "--trials") && i + 1 < argc) trials = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--seed") && i + 1 < argc) seed = strtoull(argv[++i], 0, 10);
        else if (!strcmp(argv[i], "--verbose")) verbose = 1;
        else { usage(); return 1; }
    }
    if (!custom) {
        int q = herm;
        if (q < 2 || (q & (q - 1))) { fprintf(stderr, "--herm の Q は2のべきにしてください\n"); return 1; }
        CA = q; CB = q + 1; NT = 1; TI[0] = 0; TJ[0] = 1; TC[0] = 1;
    }
    if (CA < 2 || CB < 2 || gcd(CA, CB) != 1 || CA > 200) { fprintf(stderr, "(a,b) は互いに素で a>=2, b>=2, a<=200 にしてください\n"); return 1; }
    for (int q = 0; q < NT; q++)
        if (TJ[q] >= CA || CA * TI[q] + CB * TJ[q] >= CA * CB || TC[q] == 0) { fprintf(stderr, "項 (%d,%d) は条件 j<a, a*i+b*j<a*b を満たしません\n", TI[q], TJ[q]); return 1; }
    if (S < 1 || S > MAXS || L < 1 || L > MAXL) { fprintf(stderr, "s は1..%d, l は1..%d\n", MAXS, MAXL); return 1; }
    rseed(seed);
    build_semigroup();

    clock_t t0 = clock();
    enum_points();
    printf("曲線: x^%d + y^%d", CB, CA);
    for (int q = 0; q < NT; q++) printf(" + %d*x^%d*y^%d", TC[q], TI[q], TJ[q]);
    printf(" = 0  over GF(4096)\n");
    printf("  rho(x)=%d, rho(y)=%d, 種数 g=%d, 有理点(アフィン)=%d", CA, CB, genus_, NP);
    if (NSING) printf(" (特異点 %d 個を除外)", NSING);
    printf("  [%.2fs]\n", (double)(clock() - t0) / CLOCKS_PER_SEC);

    n_ = nlen < NP ? nlen : NP;
    if (n_ < 4) { fprintf(stderr, "点が足りません\n"); return 1; }
    if (mm < 0) {
        if (kk < 0) kk = n_ / 4;
        mm = 0; while (mm < WLIM - 1 && cntS[mm] < kk) mm++;
    }
    m_ = mm;
    if (m_ >= n_) { fprintf(stderr, "m=%d は n=%d 未満にしてください\n", m_, n_); return 1; }
    build_code();
    int dstar = n_ - m_;
    printf("符号: n=%d, m=%d, k=%d, 設計最小距離 d*>=%d, 一意復号の訂正数 %d\n", n_, m_, k_, dstar, (dstar - 1) / 2);

    if (autoflag) {
        printf("  s  l   Delta   行数   列数  最大誤り数\n");
        int bs = 1, bl = 1, bt = -1; long brows = 0;
        for (int s = 1; s <= SM && s <= MAXS; s++)
            for (int l = 1; l <= LM && l <= MAXL; l++) {
                int D = find_delta(s, l); if (D < 0) continue;
                long rows = (long)n_ * s * (s + 1) / 2;
                int A = D / s + 1, tt = n_ - A; if (A > n_) tt = -1;
                printf(" %2d %2d %7d %6ld %6ld  %d%s\n", s, l, D, rows, ncols_for(l, D), tt, rows > maxrows ? "  (行数超過)" : "");
                if (rows <= maxrows && (tt > bt || (tt == bt && rows < brows))) { bt = tt; bs = s; bl = l; brows = rows; }
            }
        S = bs; L = bl;
        printf("  → s=%d, l=%d を使用\n", S, L);
    }
    int Delta = find_delta(S, L);
    if (Delta < 0) { fprintf(stderr, "Delta が見つかりません\n"); return 1; }
    int Amin = Delta / S + 1;
    int tgs = (Amin <= n_) ? n_ - Amin : -1;
    printf("復号: s=%d, l=%d, Delta=%d, 条件数=%ld, 未知数=%ld, 一致数>=%d なら必ず復元 (誤り <= %d)\n",
           S, L, Delta, (long)n_ * S * (S + 1) / 2, ncols_for(L, Delta), Amin, tgs);
    if (errs < 0) errs = tgs > 0 ? tgs : 0;
    printf("試行: 誤り %d 個 (%s), %d 回, seed=%llu\n", errs, binary ? "値=1" : "値は任意の非零", trials, (unsigned long long)seed);

    /* 点ごとの局所展開 */
    PSX = malloc(n_ * sizeof(Ser)); PSY = malloc(n_ * sizeof(Ser));
    for (int p = 0; p < n_; p++)
        if (local_series(PX[p], PY[p], S, &PSX[p], &PSY[p]) < 0) { fprintf(stderr, "特異点が混入しています\n"); return 1; }

    EW = Delta + CB + CA + 8;
    T1 = enew(); T2 = enew(); acc = calloc(m_ + 1, sizeof(gf));
    Lg = L;
    gf *Q[MAXL + 1];
    for (int t = 0; t <= L; t++) Q[t] = enew();

    int okc = 0, within = 0, sumlist = 0, maxlist = 0;
    double tint = 0, troot = 0;
    gf *msg = malloc(k_ * sizeof(gf)), *cw = malloc(n_ * sizeof(gf)), *recv = malloc(n_ * sizeof(gf));
    int *perm = malloc(n_ * sizeof(int));
    for (int tr = 0; tr < trials; tr++) {
        for (int idx = 0; idx < k_; idx++) msg[idx] = (gf)(rnd64() & 4095);
        for (int p = 0; p < n_; p++) {
            gf v = 0;
            for (int idx = 0; idx < k_; idx++) if (msg[idx]) v ^= gmul(msg[idx], ev[(size_t)idx * n_ + p]);
            cw[p] = recv[p] = v;
        }
        for (int p = 0; p < n_; p++) perm[p] = p;
        for (int p = 0; p < errs && p < n_; p++) {
            int q = p + (int)(rnd64() % (uint64_t)(n_ - p)); int tmp = perm[p]; perm[p] = perm[q]; perm[q] = tmp;
            gf ev_ = binary ? 1 : (gf)(1 + rnd64() % 4095);
            recv[perm[p]] ^= ev_;
        }
        clock_t c0 = clock();
        long rk;
        if (interpolate(S, L, Delta, recv, Q, &rk) < 0) { fprintf(stderr, "補間に失敗\n"); return 1; }
        clock_t c1 = clock();
        ncand = 0; nodes = 0; memset(acc, 0, (m_ + 1) * sizeof(gf));
        gf *Qr[MAXL + 1];
        for (int t = 0; t <= L; t++) { Qr[t] = enew(); memcpy(Qr[t], Q[t], EW * sizeof(gf)); }
        rec(Qr, m_);
        for (int t = 0; t <= L; t++) free(Qr[t]);
        clock_t c2 = clock();
        tint += (double)(c1 - c0) / CLOCKS_PER_SEC; troot += (double)(c2 - c1) / CLOCKS_PER_SEC;

        Ord *od = malloc((ncand + 1) * sizeof(Ord));
        int found = 0, win = 0;
        for (int c = 0; c < ncand; c++) {
            int A = agreement(cand[c], recv);
            od[c].err = n_ - A; od[c].idx = c;
            if (A >= Amin) win++;
            int same = 1;
            for (int idx = 0; idx < k_ && same; idx++) if (cand[c][sg[idx]] != msg[idx]) same = 0;
            if (same) found = 1;
        }
        qsort(od, ncand, sizeof(Ord), ordcmp);
        okc += found; within += win; sumlist += ncand; if (ncand > maxlist) maxlist = ncand;
        if (verbose || trials == 1) {
            printf("[%d] 補間 %.2fs (rank %ld), 根探索 %.2fs (節点 %ld), 候補 %d 個 (半径内 %d), 送信語 %s\n",
                   tr + 1, (double)(c1 - c0) / CLOCKS_PER_SEC, rk, (double)(c2 - c1) / CLOCKS_PER_SEC, nodes, ncand, win, found ? "含む" : "含まない");
            for (int c = 0; c < ncand && c < 10; c++) {
                int same = 1;
                for (int idx = 0; idx < k_ && same; idx++) if (cand[od[c].idx][sg[idx]] != msg[idx]) same = 0;
                printf("    候補 %d: 受信語との距離 %d%s\n", c + 1, od[c].err, same ? "  <== 送信符号語" : "");
            }
        }
        for (int c = 0; c < ncand; c++) free(cand[c]);
        free(od);
    }
    printf("結果: 送信符号語がリストに入った %d/%d, 平均リスト長 %.2f (最大 %d), 平均時間 補間 %.2fs / 根探索 %.2fs\n",
           okc, trials, (double)sumlist / trials, maxlist, tint / trials, troot / trials);
    return 0;
}
