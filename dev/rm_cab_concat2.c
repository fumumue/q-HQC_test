/*
 * rm_cab_concat.c
 *
 * Concatenated repeated RM(1,m) outer code + CAB AG list-decoded inner code.
 * The CAB AG implementation below is retained as the inner decoder.
 * List decoder (Guruswami-Sudan type, multiplicity s, z-degree l) for the one-point
 * AG code on  C: y^64 + y = x^5  over GF(2^12)   (genus 126, 20224 affine points).
 *   pole orders at Q_inf: x -> 64, y -> 5, basis y^i x^j (0<=j<=4), weight 5i+64j.
 *   Code: { (f(P_1),..,f(P_N)) : f in L(m Q_inf) },  k = dim = k-th semigroup element m.
 *   k can be anything from 1 up to N/2.
 *
 * Step 1  Interpolation.
 *   R = F[x,y]/(C) is a free F[y]-module with basis 1,x,..,x^4, so
 *   Q(z) = sum_a Q_a z^a,  Q_a = sum_j q_{a,j}(y) x^j  is a vector of 5(l+1) polynomials
 *   in y.  We want Q != 0 of minimal weighted degree (pole(Q_a) + a*m) such that
 *   Q(x,y,z) has multiplicity >= s at every (P, r_P).  y - y_P is a local parameter at
 *   every point with x != 0, so each condition is a linear functional on the Hasse
 *   derivatives (in y) of the components.  The module is built with a Kotter-type
 *   iteration (one pivot per condition, weighted leading terms, no truncation).
 *   Points with x = 0 (64 of them, where y is ramified) are not used for interpolation.
 * Step 2  Root finding.
 *   Over a y0 with Tr(y0) != 0 the ring R is (locally) F[[t]]^5, t = y - y0, one factor
 *   for each of the 5 points above y0.  A Roth-Ruckenstein search finds all power-series
 *   roots of Q(z) at each of the 5 points (tau = m/5+1 coefficients); every 5-tuple
 *   of roots is turned into f = sum_j x^j p_j(y) by a triangular solve, requiring
 *   deg p_j <= (m-64j)/5.  Each f is checked against the received word.
 * Output: all codewords within distance 'radius' of the received word.
 *
 * Guarantee (all errors counted on the used points):  list contains every codeword with
 *   s*(n_used - t) > Delta,   where Delta is the weighted degree of the interpolated Q.
 *
 * Build:  cc -O2 -march=native -std=c11 -fopenmp cab_ag_list_decoder.c -o cab_ag_list_decoder
 *         (-fopenmp optional)
 * Planner: ./cab_ag_list_decoder --opt-t N k   (given dimension -> best error count)
 *          ./cab_ag_list_decoder --opt-k N e   (given error count -> best dimension)
 * Run:    ./rm_cab_concat rm_m multiplicity N_AG [error_percent] [seed] [s] [l] [radius]
 *         error_percent (default 30): error weight w = round(N_AG * error_percent / 100),
 *                       i.e. 30% of all N_AG symbols are replaced by a random nonzero error.
 *         s = l = 0 (default): choose the cheapest (s,l) that reaches 'radius'.
 *         radius (default = error_weight): decoding radius t of the list decoder.
 * Example: ./rm_cab_concat 10 3 20000            (30% errors, random seed)
 *          ./rm_cab_concat 10 3 20000 30 1       (30% errors, seed 1)
 * The last line of the output is one machine-readable 'SUMMARY ...' line (see run_eval.sh).
 * Output:  recovered_error.txt (closest list member): index recovered_E original_E
 */
#define _POSIX_C_SOURCE 200809L
#include <stdint.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif
#if defined(__x86_64__) && defined(__GNUC__)
#include <immintrin.h>
#define HAVE_X86_SIMD 1
#endif

#define Q 4096
#define MASK 0x0fff
#define RED 0x1053
#define MAX_POINTS 20300
#define WTX 64
#define WTY 5
#define GENUS 126
#define WLIM 200000
#define MAXL1 16
#define MAXD (5 * MAXL1)
#define MAXS 4
#define MAXLIST 512

typedef uint16_t gf;

/* ------------------------------------------------------------ GF(4096) */
static gf gexp[2 * 4095 + 2];
static int glog[Q];
static gf (*MUL)[Q];

static void gf_init(void) {
    unsigned x = 1;
    for (int i = 0; i < 4095; ++i) {
        gexp[i] = (gf)x; glog[x] = i;
        x <<= 1;
        if (x & 0x1000u) x ^= RED;
    }
    if (x != 1) { fprintf(stderr, "polynomial not primitive\n"); exit(2); }
    for (int i = 4095; i < 2 * 4095 + 2; ++i) gexp[i] = gexp[i - 4095];
    glog[0] = -1;
    MUL = malloc((size_t)Q * Q * sizeof(gf));
    if (!MUL) { fprintf(stderr, "alloc failed\n"); exit(2); }
    for (int a = 0; a < Q; ++a) {
        MUL[a][0] = 0;
        for (int b = 1; b < Q; ++b) MUL[a][b] = a ? gexp[glog[a] + glog[b]] : 0;
    }
}
/* log-table multiplication: small tables, good for scattered scalar products */
static inline gf gm(gf a, gf b) { return (a && b) ? gexp[glog[a] + glog[b]] : 0; }
static inline gf ginv(gf a) { return gexp[4095 - glog[a]]; }
static inline gf gpow4(gf a) { gf s = gm(a, a); return gm(s, s); }

static uint32_t rng_state = 1;
static uint32_t rnd32(void) {
    rng_state ^= rng_state << 13; rng_state ^= rng_state >> 17; rng_state ^= rng_state << 5;
    return rng_state;
}
static double now(void) {
    struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
    return ts.tv_sec + 1e-9 * ts.tv_nsec;
}

/* ------------------------------------------------------ curve points */
static gf px[MAX_POINTS], py[MAX_POINTS];
static int npoints;
static void enumerate_points(void) {
    gf lmap[Q];
    for (int y = 0; y < Q; ++y) {
        gf t = (gf)y;
        for (int s = 0; s < 6; ++s) t = gm(t, t);
        lmap[y] = t ^ (gf)y;
    }
    npoints = 0;
    for (int x = 0; x < Q; ++x) {
        gf x2 = gm((gf)x, (gf)x), x4 = gm(x2, x2);
        gf rhs = gm(x4, (gf)x);
        for (int y = 0; y < Q; ++y)
            if (lmap[y] == rhs) {
                if (npoints >= MAX_POINTS) { fprintf(stderr, "overflow\n"); exit(2); }
                px[npoints] = (gf)x; py[npoints] = (gf)y; ++npoints;
            }
    }
}

/* ----------------------------------------------- weights / semigroup */
static inline int w_j(int w) { return (4 * w) % 5; }
static inline int is_member(int w) { return w >= 0 && w >= WTX * w_j(w); }
static inline int w_i(int w) { return (w - WTX * w_j(w)) / WTY; }
static int ell_[WLIM];            /* ell_[W] = dim L(W Q_inf) */

/* evaluate sum fcoef[w] * monomial_w at the given points */
static void eval_code(gf *out, const gf *fcoef, int m, const gf *X, const gf *Y, int n) {
    int L = m / WTY + 1;
    gf *fy = calloc((size_t)5 * L, sizeof(gf));
    for (int w = 0; w <= m; ++w)
        if (is_member(w) && fcoef[w]) fy[(size_t)w_j(w) * L + w_i(w)] = fcoef[w];
    for (int p = 0; p < n; ++p) {
        const gf *row = MUL[Y[p]];
        gf a0 = 0, a1 = 0, a2 = 0, a3 = 0, a4 = 0;
        for (int t = L - 1; t >= 0; --t) {
            a0 = row[a0] ^ fy[t];         a1 = row[a1] ^ fy[L + t];
            a2 = row[a2] ^ fy[2 * L + t]; a3 = row[a3] ^ fy[3 * L + t];
            a4 = row[a4] ^ fy[4 * L + t];
        }
        const gf *rx = MUL[X[p]];
        gf v = a4;
        v = rx[v] ^ a3; v = rx[v] ^ a2; v = rx[v] ^ a1; v = rx[v] ^ a0;
        out[p] = v;
    }
    free(fy);
}

/* ------------------------------------------------- local series tools */
/* u(t): x-coordinate shift along the curve, (x+u)^5 = x^5 + t + t^64 */
static void u_series(gf x, gf *u, int T) {
    gf xi4 = ginv(gpow4(x));
    u[0] = 0;
    for (int i = 1; i < T; ++i) {
        gf v = (i == 1) ^ (i == 64);
        if (i % 4 == 0) v ^= gm(x, gpow4(u[i / 4]));
        for (int a = 1; 4 * a <= i - 1; ++a) v ^= gm(gpow4(u[a]), u[i - 4 * a]);
        u[i] = gm(v, xi4);
    }
}
static void ser_mul(gf *out, const gf *a, const gf *b, int T) {
    memset(out, 0, (size_t)T * sizeof(gf));
    for (int i = 0; i < T; ++i) {
        if (!a[i]) continue;
        const gf *row = MUL[a[i]];
        gf *o = out + i;
        for (int k = 0; k < T - i; ++k) o[k] ^= row[b[k]];
    }
}
static void ser_sq(gf *out, const gf *a, int T) {
    memset(out, 0, (size_t)T * sizeof(gf));
    for (int i = 0; 2 * i < T; ++i) out[2 * i] = gm(a[i], a[i]);
}
/* X[j] = (x+u)^j, j=0..4, each of length T */
static void make_X(gf x, gf **Xj, int T) {
    gf *u = malloc((size_t)T * sizeof(gf));
    u_series(x, u, T);
    memset(Xj[0], 0, (size_t)T * sizeof(gf)); Xj[0][0] = 1;
    memcpy(Xj[1], u, (size_t)T * sizeof(gf)); Xj[1][0] ^= x;
    ser_sq(Xj[2], Xj[1], T);
    ser_mul(Xj[3], Xj[2], Xj[1], T);
    ser_sq(Xj[4], Xj[2], T);
    free(u);
}


/* ------------------------------------------------------------- SIMD kernels
 * Multiplication of a vector by a *fixed* scalar a over GF(4096):
 *   a*x = T0[x&15] ^ T1[(x>>4)&15] ^ T2[x>>8]   with 16-entry byte tables (pshufb),
 * 16 elements per AVX2 register.  Used for: axpy (dst ^= a*src), Horner evaluation of
 * all components at once, and multiplication of a vector by (y - y_b). */
typedef struct { unsigned char t[6][16]; } MT;
static int have_avx2 = 0;
static void mt_build(MT *mt, gf a) {
    for (int k = 0; k < 3; ++k)
        for (int nib = 0; nib < 16; ++nib) {
            gf v = MUL[a][nib << (4 * k)];
            mt->t[2 * k][nib] = (unsigned char)(v & 0xFF);
            mt->t[2 * k + 1][nib] = (unsigned char)(v >> 8);
        }
}
#ifdef HAVE_X86_SIMD
#define LOADT(mt, T) do { for (int q_ = 0; q_ < 6; ++q_) \
    T[q_] = _mm256_broadcastsi128_si256(_mm_loadu_si128((const __m128i *)(mt)->t[q_])); } while (0)
__attribute__((target("avx2"), always_inline)) static inline
__m256i mulv(__m256i x, const __m256i *T, __m256i m0f) {
    __m256i i0 = _mm256_and_si256(x, m0f);
    __m256i i1 = _mm256_and_si256(_mm256_srli_epi16(x, 4), m0f);
    __m256i i2 = _mm256_and_si256(_mm256_srli_epi16(x, 8), m0f);
    __m256i lo = _mm256_xor_si256(_mm256_xor_si256(_mm256_shuffle_epi8(T[0], i0), _mm256_shuffle_epi8(T[2], i1)),
                                  _mm256_shuffle_epi8(T[4], i2));
    __m256i hi = _mm256_xor_si256(_mm256_xor_si256(_mm256_shuffle_epi8(T[1], i0), _mm256_shuffle_epi8(T[3], i1)),
                                  _mm256_shuffle_epi8(T[5], i2));
    return _mm256_xor_si256(lo, _mm256_slli_epi16(hi, 8));
}
__attribute__((target("avx2")))
static void axpy_avx2(gf *dst, const gf *src, size_t len, const gf *row, const MT *mt) {
    __m256i T[6]; LOADT(mt, T);
    const __m256i m0f = _mm256_set1_epi16(0x000F);
    size_t t = 0;
    for (; t + 16 <= len; t += 16) {
        __m256i x = _mm256_loadu_si256((const __m256i *)(src + t));
        __m256i d = _mm256_loadu_si256((const __m256i *)(dst + t));
        _mm256_storeu_si256((__m256i *)(dst + t), _mm256_xor_si256(d, mulv(x, T, m0f)));
    }
    for (; t < len; ++t) dst[t] ^= row[src[t]];
}
__attribute__((target("avx2")))
static void horner_avx2(const gf *cur, gf *quo, int len, int Dp, const MT *mt, gf *accout) {
    __m256i T[6]; LOADT(mt, T);
    const __m256i m0f = _mm256_set1_epi16(0x000F);
    int nv = Dp / 16;
    __m256i acc[MAXD / 16 + 1];
    for (int v = 0; v < nv; ++v) acc[v] = _mm256_setzero_si256();
    for (int t = len - 1; t >= 0; --t) {
        const gf *rw = cur + (size_t)t * Dp;
        gf *qo = quo + (size_t)(t - 1) * Dp;
        for (int v = 0; v < nv; ++v) {
            __m256i a = _mm256_xor_si256(mulv(acc[v], T, m0f), _mm256_loadu_si256((const __m256i *)(rw + 16 * v)));
            acc[v] = a;
            if (t >= 1) _mm256_storeu_si256((__m256i *)(qo + 16 * v), a);
        }
    }
    for (int v = 0; v < nv; ++v) _mm256_storeu_si256((__m256i *)(accout + 16 * v), acc[v]);
}
__attribute__((target("avx2")))
static void shift_avx2(gf *a, size_t N, int Dp, const MT *mt) {
    __m256i T[6]; LOADT(mt, T);
    const __m256i m0f = _mm256_set1_epi16(0x000F);
    for (size_t i = N; i >= 16;) {
        i -= 16;
        __m256i p = mulv(_mm256_loadu_si256((const __m256i *)(a + i)), T, m0f);
        if (i >= (size_t)Dp) p = _mm256_xor_si256(p, _mm256_loadu_si256((const __m256i *)(a + i - Dp)));
        _mm256_storeu_si256((__m256i *)(a + i), p);
    }
}
#endif
static inline void axpy(gf *dst, const gf *src, size_t len, const gf *row, const MT *mt) {
#ifdef HAVE_X86_SIMD
    if (have_avx2) { axpy_avx2(dst, src, len, row, mt); return; }
#endif
    (void)mt;
    for (size_t t = 0; t < len; ++t) dst[t] ^= row[src[t]];
}
/* acc = remainder, quo = quotient of (cur / (y - yb)), all D components interleaved */
static void horner(const gf *cur, gf *quo, int len, int Dp, const gf *rowy, const MT *mt, gf *acc) {
#ifdef HAVE_X86_SIMD
    if (have_avx2) { horner_avx2(cur, quo, len, Dp, mt, acc); return; }
#endif
    (void)mt;
    memset(acc, 0, (size_t)Dp * sizeof(gf));
    for (int t = len - 1; t >= 0; --t)
        for (int c = 0; c < Dp; ++c) {
            acc[c] = rowy[acc[c]] ^ cur[(size_t)t * Dp + c];
            if (t >= 1) quo[(size_t)(t - 1) * Dp + c] = acc[c];
        }
}
/* a (len rows of Dp) *= (y - yb); capacity for len+1 rows must be present */
static void shift_rows(gf *a, int len, int Dp, const gf *rowy, const MT *mt) {
    size_t N = (size_t)(len + 1) * Dp;
#ifdef HAVE_X86_SIMD
    if (have_avx2) { shift_avx2(a, N, Dp, mt); return; }
#endif
    (void)mt;
    for (size_t i = N; i-- > (size_t)Dp;) a[i] = a[i - Dp] ^ rowy[a[i]];
    for (int i = 0; i < Dp; ++i) a[i] = rowy[a[i]];
}

/* ---------------------------------------------------------- interpolation */
typedef struct { gf *c; int len, cap; } Poly;
/* interleaved vector: coefficient t of component c is c[t*Dp + c] */
typedef struct { gf *c; int len; size_t cap; long wdeg; } Vec;
typedef struct { gf *b; size_t cap; } Scratch;

static void ensure_vec(Vec *v, int rows, int Dp) {
    size_t need = (size_t)rows * Dp;
    if (need <= v->cap) return;
    size_t nc = v->cap * 2;
    if (nc < need) nc = need;
    if (nc < (size_t)64 * Dp) nc = (size_t)64 * Dp;
    v->c = realloc(v->c, nc * sizeof(gf));
    if (!v->c) { fprintf(stderr, "alloc failed\n"); exit(3); }
    memset(v->c + v->cap, 0, (nc - v->cap) * sizeof(gf));
    v->cap = nc;
}
static void kill_vec(Vec *v) { free(v->c); v->c = NULL; v->len = 0; v->cap = 0; }
static inline long vkey(const Vec *v, int pos) { return v->wdeg * 128 + pos; }

static gf val[MAXD][MAXD][MAXS];

typedef struct { int nq; Poly q[MAXD]; long wdeg; } QPoly;   /* result of interpolation */

static void interpolate(const gf *r, const gf *X, const gf *Y, const int *use, int nu,
                        int m, int S, int L, long bound, QPoly *res) {
    int D = 5 * (L + 1), Dp = (D + 15) & ~15;
    Vec *B = calloc((size_t)D, sizeof(Vec));
    Scratch *scr = calloc((size_t)D, sizeof(Scratch));
    /* Truncation: only the minimal vector is needed and it has weighted degree <= bound,
     * so vectors above the bound can be dropped without changing the result. */
    if (bound < 0) bound = 1L << 60;
    for (int i = 0; i < D; ++i) {
        B[i].wdeg = WTX * (i % 5) + (long)(i / 5) * m;
        if (B[i].wdeg > bound) continue;
        ensure_vec(&B[i], 1, Dp); B[i].c[i] = 1; B[i].len = 1;
    }
    int *cnt = calloc(Q + 1, sizeof(int)), *ord = malloc((size_t)nu * sizeof(int));
    for (int q = 0; q < nu; ++q) cnt[Y[use[q]] + 1]++;
    for (int v = 0; v < Q; ++v) cnt[v + 1] += cnt[v];
    for (int q = 0; q < nu; ++q) ord[cnt[Y[use[q]]]++] = use[q];

    static unsigned char bin[MAXL1][MAXL1];     /* binomial parity */
    for (int a = 0; a < MAXL1; ++a)
        for (int b = 0; b <= a; ++b) bin[a][b] = ((b & a) == b);

    int idx = 0;
    while (idx < nu) {
        gf yb = Y[ord[idx]];
        int end = idx;
        while (end < nu && Y[ord[end]] == yb) ++end;
        const gf *rowy = MUL[yb];
        MT mty;
        if (have_avx2) mt_build(&mty, yb);

        /* Hasse derivatives (orders 0..S-1) of all components at y = yb */
        #pragma omp parallel for schedule(dynamic, 1)
        for (int i = 0; i < D; ++i) {
            if (B[i].wdeg > bound) continue;
            int len = B[i].len;
            size_t need = (size_t)2 * len * Dp;
            if (scr[i].cap < need) { free(scr[i].b); scr[i].b = malloc(need * sizeof(gf)); scr[i].cap = need; }
            gf *qa = scr[i].b, *qb = scr[i].b + (size_t)len * Dp;
            const gf *cur = B[i].c;
            gf acc[MAXD + 16];
            for (int al = 0; al < S; ++al) {
                if (len == 0) { for (int c = 0; c < D; ++c) val[i][c][al] = 0; continue; }
                gf *quo = (al % 2 == 0) ? qa : qb;
                horner(cur, quo, len, Dp, rowy, &mty, acc);
                for (int c = 0; c < D; ++c) val[i][c][al] = acc[c];
                cur = quo; --len;
            }
        }

        for (int q = idx; q < end; ++q) {
            int p = ord[q];
            gf xp = X[p], rp = r[p];
            gf ser[5][MAXS];
            {
                gf u[MAXS]; u_series(xp, u, MAXS);
                gf x1[MAXS], x2[MAXS], x3[MAXS], x4[MAXS], one[MAXS] = {1};
                memcpy(x1, u, sizeof(u)); x1[0] ^= xp;
                ser_sq(x2, x1, MAXS); ser_mul(x3, x2, x1, MAXS); ser_sq(x4, x2, MAXS);
                memcpy(ser[0], one, sizeof(one)); memcpy(ser[1], x1, sizeof(x1));
                memcpy(ser[2], x2, sizeof(x2)); memcpy(ser[3], x3, sizeof(x3)); memcpy(ser[4], x4, sizeof(x4));
            }
            gf rpw[MAXL1 + 1]; rpw[0] = 1;
            for (int a = 1; a <= L; ++a) rpw[a] = gm(rpw[a - 1], rp);

            for (int be = 0; be < S; ++be) {
                for (int al = 0; al < S - be; ++al) {
                    /* weights  W[c][a1] = C(a,be) r^(a-be) ser_j[al-a1] */
                    static gf Wt[MAXD][MAXS];
                    for (int c = 0; c < D; ++c) {
                        int a = c / 5, j = c % 5;
                        for (int a1 = 0; a1 <= al; ++a1)
                            Wt[c][a1] = (a >= be && bin[a][be]) ? gm(rpw[a - be], ser[j][al - a1]) : 0;
                    }
                    gf d[MAXD];
                    int ip = -1;
                    for (int i = 0; i < D; ++i) {
                        if (B[i].wdeg > bound) { d[i] = 0; continue; }
                        gf sacc = 0;
                        for (int c = 0; c < D; ++c)
                            for (int a1 = 0; a1 <= al; ++a1)
                                if (Wt[c][a1]) sacc ^= gm(Wt[c][a1], val[i][c][a1]);
                        d[i] = sacc;
                        if (sacc && (ip < 0 || vkey(&B[i], i) < vkey(&B[ip], ip))) ip = i;
                    }
                    if (ip < 0) continue;
                    gf dinv = ginv(d[ip]);

                    #pragma omp parallel for schedule(dynamic, 1)
                    for (int i = 0; i < D; ++i) {
                        if (i == ip || !d[i]) continue;
                        gf ratio = gm(d[i], dinv);
                        const gf *rr = MUL[ratio];
                        MT mt;
                        if (have_avx2) mt_build(&mt, ratio);
                        int Ls = B[ip].len;
                        ensure_vec(&B[i], Ls, Dp);
                        axpy(B[i].c, B[ip].c, (size_t)Ls * Dp, rr, &mt);
                        if (B[i].len < Ls) B[i].len = Ls;
                        for (int c = 0; c < D; ++c)
                            for (int a1 = 0; a1 < S; ++a1) val[i][c][a1] ^= rr[val[ip][c][a1]];
                    }
                    /* pivot *= (y - yb) */
                    ensure_vec(&B[ip], B[ip].len + 1, Dp);
                    shift_rows(B[ip].c, B[ip].len, Dp, rowy, &mty);
                    B[ip].len++;
                    for (int c = 0; c < D; ++c) {
                        for (int a1 = S - 1; a1 >= 1; --a1) val[ip][c][a1] = val[ip][c][a1 - 1];
                        val[ip][c][0] = 0;
                    }
                    B[ip].wdeg += WTY;
                    if (B[ip].wdeg > bound) kill_vec(&B[ip]);
                }
            }
        }
        idx = end;
    }
    free(cnt); free(ord);
    int im = -1;
    for (int i = 0; i < D; ++i)
        if (B[i].wdeg <= bound && (im < 0 || vkey(&B[i], i) < vkey(&B[im], im))) im = i;
    if (im < 0) { fprintf(stderr, "interpolation: no vector within the degree bound\n"); exit(3); }
    res->nq = D; res->wdeg = B[im].wdeg;
    for (int c = 0; c < D; ++c) {
        int ln = B[im].len;
        while (ln > 0 && !B[im].c[(size_t)(ln - 1) * Dp + c]) --ln;
        res->q[c].len = ln; res->q[c].cap = ln;
        res->q[c].c = malloc((size_t)(ln ? ln : 1) * sizeof(gf));
        for (int t = 0; t < ln; ++t) res->q[c].c[t] = B[im].c[(size_t)t * Dp + c];
    }
    for (int i = 0; i < D; ++i) { free(B[i].c); free(scr[i].b); }
    free(B); free(scr);
}

/* --------------------------------------------------- Taylor shift (y0) */
static void taylor(const gf *q, int len, gf y0, gf *out, int T) {
    const gf *row = MUL[y0];
    gf *cur = malloc((size_t)(len + 1) * sizeof(gf)), *nxt = malloc((size_t)(len + 1) * sizeof(gf));
    memcpy(cur, q, (size_t)len * sizeof(gf));
    int cl = len;
    for (int al = 0; al < T; ++al) {
        if (cl == 0) { out[al] = 0; continue; }
        gf acc = 0;
        for (int t = cl - 1; t >= 0; --t) {
            acc = row[acc] ^ cur[t];
            if (t >= 1) nxt[t - 1] = acc;
        }
        out[al] = acc;
        gf *tmp = cur; cur = nxt; nxt = tmp;
        --cl;
    }
    free(cur); free(nxt);
}

/* ------------------------------------------------ Roth-Ruckenstein */
typedef struct {
    int L, tau;
    int nroots;
    gf *roots[MAXLIST];
    int overflow, precfail;
    gf *series;
} RR;

static void rr_rec(RR *R, int depth, gf **P, int prec) {
    int L = R->L;
    /* valuation */
    int v = prec;
    for (int a = 0; a <= L; ++a) {
        int t = 0;
        while (t < prec && !P[a][t]) ++t;
        if (t < v) v = t;
    }
    if (v >= prec) { R->precfail = 1; return; }
    int np = prec - v;
    if (np < 1) { R->precfail = 1; return; }
    gf p0[MAXL1];
    for (int a = 0; a <= L; ++a) p0[a] = P[a][v];
    int dg = L; while (dg > 0 && !p0[dg]) --dg;
    if (dg == 0) return;                      /* nonzero constant: no root */
    for (int c = 0; c < Q; ++c) {
        gf acc = 0;
        for (int a = dg; a >= 0; --a) acc = gm(acc, (gf)c) ^ p0[a];
        if (acc) continue;
        R->series[depth] = (gf)c;
        if (depth == R->tau - 1) {
            if (R->nroots >= MAXLIST) { R->overflow = 1; return; }
            R->roots[R->nroots] = malloc((size_t)R->tau * sizeof(gf));
            memcpy(R->roots[R->nroots], R->series, (size_t)R->tau * sizeof(gf));
            R->nroots++;
            continue;
        }
        /* child: P'_b = t^b sum_{a>=b} C(a,b) c^{a-b} P_a (after dividing by t^v) */
        gf **C = malloc((size_t)(L + 1) * sizeof(gf *));
        gf cp[MAXL1 + 1]; cp[0] = 1;
        for (int a = 1; a <= L; ++a) cp[a] = gm(cp[a - 1], (gf)c);
        for (int b = 0; b <= L; ++b) {
            C[b] = calloc((size_t)np, sizeof(gf));
            for (int a = b; a <= L; ++a) {
                if ((b & a) != b) continue;
                gf co = cp[a - b];
                if (!co) continue;
                const gf *row = MUL[co];
                for (int t = 0; t + b < np; ++t) C[b][t + b] ^= row[P[a][t + v]];
            }
        }
        rr_rec(R, depth + 1, C, np);
        for (int b = 0; b <= L; ++b) free(C[b]);
        free(C);
        if (R->overflow) return;
    }
}

/* -------------------------------------------------------------- main */
static void shuffle_int(int *v, int n) {
    for (int i = n - 1; i > 0; --i) {
        int j = (int)(rnd32() % (uint32_t)(i + 1));
        int t = v[i]; v[i] = v[j]; v[j] = t;
    }
}
static long unknowns(long Delta, int m, int L) {
    long u = 0;
    for (int a = 0; a <= L; ++a) {
        long W = Delta - (long)a * m;
        if (W < 0) break;
        u += ell_[W];
    }
    return u;
}
static long min_delta(long C, int m, int L) {
    long lo = 0, hi = WLIM - 1;
    if (unknowns(hi, m, L) <= C) return -1;
    while (lo < hi) {
        long mid = (lo + hi) / 2;
        if (unknowns(mid, m, L) > C) hi = mid; else lo = mid + 1;
    }
    return lo;
}


/* ------------------------------------------------ parameter planner */
static int semigroup_m(int k) {
    int c = 0;
    for (int w = 0; w < WLIM; ++w) if (is_member(w) && ++c == k) return w;
    return -1;
}
static int unique_tmax(int n, int m) {         /* basic algorithm, guaranteed */
    int tg = -1, Wn = 0;
    for (int e = 0; e < n; ++e) {
        while (Wn < WLIM - 1 && ell_[Wn] <= e) ++Wn;
        if (Wn + m < n - e) tg = e; else break;
    }
    return tg;
}
/* best list radius over s<=3, l<=12; also the cheapest (s,l) reaching `need` (if need>=0) */
static int list_best(int nu, int m, int need, int *bs, int *bl, int *bcostS, int *bcostL, long *bcost) {
    int best = -1; *bcost = -1;
    for (int s = 1; s <= 3; ++s)
        for (int l = 1; l <= 12; ++l) {
            long C = (long)nu * s * (s + 1) / 2, Dl = min_delta(C, m, l);
            if (Dl < 0) continue;
            int tm = nu - (int)(Dl / s) - 1;
            if (tm > best) { best = tm; *bs = s; *bl = l; }
            long cost = C * 25L * (l + 1) * (l + 1);
            if (need >= 0 && tm >= need && (*bcost < 0 || cost < *bcost)) { *bcost = cost; *bcostS = s; *bcostL = l; }
        }
    return best;
}
static int plan_mode(int argc, char **argv) {
    int mode_t = !strcmp(argv[1], "--opt-t"), mode_k = !strcmp(argv[1], "--opt-k");
    if ((!mode_t && !mode_k) || argc < 4) {
        fprintf(stderr, "usage: %s --opt-t N k   (given dimension, best error count)\n"
                        "       %s --opt-k N e   (given error count, best dimension)\n", argv[0], argv[0]);
        return 2;
    }
    int n = atoi(argv[2]), arg = atoi(argv[3]);
    gf_init(); enumerate_points();
    if (n < 2 || n > npoints) { fprintf(stderr, "N must be in 2..%d\n", npoints); return 2; }
    { int c = 0; for (int ww = 0; ww < WLIM; ++ww) { c += is_member(ww); ell_[ww] = c; } }
    int nu = 0; for (int i = 0; i < n; ++i) if (px[i]) ++nu;
    if (mode_t) {
        int k = arg, m = semigroup_m(k);
        if (k < 1 || k > n / 2 || m < 0 || m >= n) { fprintf(stderr, "need 1 <= k <= N/2\n"); return 2; }
        printf("N=%d, k=%d  ->  m=%d, designed distance >= %d\n", n, k, m, n - m);
        int tu = unique_tmax(n, m);
        printf("unique decoding (cab_ag_error_recovery): guaranteed t=%d (%.1f%%)\n", tu, 100.0 * tu / n);
        printf("list decoding (cab_ag_list_decoder), best l for each s:\n");
        int gbs = 1, gbl = 1;
        int gbest = -1;
        for (int s = 1; s <= 3; ++s) {
            int bt = -1, bl = 0;
            for (int l = 1; l <= 12; ++l) {
                long C = (long)nu * s * (s + 1) / 2, Dl = min_delta(C, m, l);
                if (Dl < 0) continue;
                int tm = nu - (int)(Dl / s) - 1;
                if (tm > bt) { bt = tm; bl = l; }
            }
            if (bt < 0) continue;
            long C = (long)nu * s * (s + 1) / 2;
            printf("  s=%d l=%2d : t=%d (%.1f%%), relative cost %.2e\n", s, bl, bt, 100.0 * bt / n,
                   (double)C * 25 * (bl + 1) * (bl + 1));
            if (bt > gbest) { gbest = bt; gbs = s; gbl = bl; }
        }
        printf("=> max radius: t=%d with s=%d l=%d   (run: ./cab_ag_list_decoder seed %d %d %d %d %d)\n",
               gbest, gbs, gbl, n, k, gbest, gbs, gbl);
        printf("   cheapest above the unique radius: ");
        { int bs, bl, cs, cl; long bc;
          int need = tu + 1;
          if (list_best(nu, m, need, &bs, &bl, &cs, &cl, &bc) >= need && bc >= 0)
              printf("t=%d reachable with s=%d l=%d\n", need, cs, cl);
          else printf("none (list decoding does not beat unique here)\n"); }
        return 0;
    }
    /* mode_k */
    int e = arg;
    int lo = 0, hi = n / 2;           /* largest k with unique_tmax >= e */
    while (lo < hi) {
        int mid = (lo + hi + 1) / 2, m = semigroup_m(mid);
        if (m >= 0 && m < n && unique_tmax(n, m) >= e) lo = mid; else hi = mid - 1;
    }
    int ku = lo;
    lo = 0; hi = n / 2;               /* largest k for which some (s,l) reaches e */
    while (lo < hi) {
        int mid = (lo + hi + 1) / 2, m = semigroup_m(mid), bs, bl, cs, cl; long bc;
        if (m >= 0 && m < n && list_best(nu, m, e, &bs, &bl, &cs, &cl, &bc) >= e && bc >= 0) lo = mid; else hi = mid - 1;
    }
    int kl = lo;
    printf("N=%d, errors e=%d (%.1f%%)\n", n, e, 100.0 * e / n);
    if (ku >= 1) { int m = semigroup_m(ku);
        printf("unique decoding : max k=%d (rate %.3f), m=%d   (run: ./cab_ag_error_recovery seed %d %d %d)\n",
               ku, (double)ku / n, m, n, ku, e); }
    else printf("unique decoding : e is beyond the guaranteed radius for every k\n");
    if (kl >= 1) { int m = semigroup_m(kl), bs, bl, cs, cl; long bc;
        list_best(nu, m, e, &bs, &bl, &cs, &cl, &bc);
        printf("list decoding   : max k=%d (rate %.3f), m=%d, cheapest (s,l)=(%d,%d)   (run: ./cab_ag_list_decoder seed %d %d %d %d %d)\n",
               kl, (double)kl / n, m, cs, cl, n, kl, e, cs, cl); }
    else printf("list decoding   : e is beyond the guaranteed radius for every k\n");
    return 0;
}


/* --------------------- outer repeated RM(1,m) code --------------------- */
static void rm_encode_bits(uint32_t message, int rm_m, int8_t *out) {
    int nn = 1 << rm_m;
    for (int x = 0; x < nn; ++x) {
        int bit = (int)(message & 1u) ^
                  __builtin_parity((message >> 1) & (uint32_t)x);
        out[x] = bit ? -1 : 1;
    }
}
static void rm_repeat_encode(uint32_t message, int rm_m, int mult, int8_t *out) {
    int nn = 1 << rm_m;
    int8_t *base = malloc((size_t)nn);
    if (!base) { fprintf(stderr, "RM allocation failed\n"); exit(3); }
    rm_encode_bits(message, rm_m, base);
    for (int d = 0; d < mult; ++d)
        memcpy(out + (size_t)d * nn, base, (size_t)nn);
    free(base);
}
static uint32_t rm_repeat_decode(const int8_t *received, int rm_m, int mult,
                                 int32_t *metric) {
    int nn = 1 << rm_m;
    int32_t *F = calloc((size_t)nn, sizeof(int32_t));
    if (!F) { fprintf(stderr, "RM decode allocation failed\n"); exit(3); }
    for (int x = 0; x < nn; ++x)
        for (int d = 0; d < mult; ++d)
            F[x] += received[(size_t)d * nn + x];
    for (int len = 1; len < nn; len <<= 1)
        for (int i = 0; i < nn; i += 2 * len)
            for (int j = 0; j < len; ++j) {
                int32_t a = F[i + j], b = F[i + j + len];
                F[i + j] = a + b;
                F[i + j + len] = a - b;
            }
    int best = 0;
    int32_t bestv = -1;
    for (int i = 0; i < nn; ++i) {
        int32_t v = F[i] < 0 ? -F[i] : F[i];
        if (v > bestv) { bestv = v; best = i; }
    }
    uint32_t msg = (uint32_t)best << 1;
    if (F[best] < 0) msg |= 1u;
    if (metric) *metric = bestv;
    free(F);
    return msg;
}
static int rm_candidate_check(const gf *fc, int pole_m, int rm_m, int mult,
                              size_t outer_bits, uint32_t *decoded,
                              int32_t *metric_out) {
    size_t nsym = (outer_bits + 11u) / 12u, got = 0;
    int8_t *bits = malloc(outer_bits);
    if (!bits) return -1;
    for (int ww = 0; ww <= pole_m && got < nsym; ++ww) {
        if (!is_member(ww)) continue;
        gf v = fc[ww];
        for (int b = 0; b < 12 && got * 12u + (size_t)b < outer_bits; ++b)
            bits[got * 12u + (size_t)b] = (v & (1u << b)) ? -1 : 1;
        ++got;
    }
    if (got != nsym) { free(bits); return -1; }
    int32_t metric = 0;
    uint32_t msg = rm_repeat_decode(bits, rm_m, mult, &metric);
    int8_t *expected = malloc(outer_bits);
    if (!expected) { free(bits); return -1; }
    rm_repeat_encode(msg, rm_m, mult, expected);
    int mismatch = 0;
    for (size_t i = 0; i < outer_bits; ++i)
        if (bits[i] != expected[i]) ++mismatch;
    free(expected);
    free(bits);
    *decoded = msg;
    *metric_out = metric;
    return mismatch;
}

int main(int argc, char **argv) {
    if (argc < 4 || argc > 9) {
        fprintf(stderr, "usage: %s rm_m multiplicity N_AG [error_percent=30] [seed] [s] [l] [radius]\n", argv[0]);
        return 2;
    }
    int rm_m = atoi(argv[1]), multiplicity = atoi(argv[2]);
    int n = atoi(argv[3]);
    double err_percent = argc > 4 ? atof(argv[4]) : 30.0;
    if (err_percent < 0.0 || err_percent > 100.0) {
        fprintf(stderr, "error_percent must be in 0..100\n"); return 2;
    }
    int w = (int)((double)n * err_percent / 100.0 + 0.5);
    unsigned seed = argc > 5 ? (unsigned)strtoul(argv[5], NULL, 0) : (unsigned)time(NULL);
    int S = argc > 6 ? atoi(argv[6]) : 0;
    int L = argc > 7 ? atoi(argv[7]) : 0;
    size_t outer_bits = (size_t)(1u << (rm_m >= 1 && rm_m <= 20 ? rm_m : 1)) * (size_t)(multiplicity > 0 ? multiplicity : 1);
    int radius = argc > 8 ? atoi(argv[8]) : w;
    if (rm_m < 1 || rm_m > 20 || multiplicity < 1 ||
        outer_bits / (size_t)multiplicity != (size_t)(1u << rm_m) ||
        outer_bits > (size_t)12 * (MAX_POINTS / 2) ||
        outer_bits > SIZE_MAX / sizeof(int8_t) ||
        n <= 1 || w < 0 || w > n ||
        S < 0 || S > MAXS || L < 0 || L >= MAXL1 || radius < 0 || radius > n) {
        fprintf(stderr, "invalid parameters; require rm_m=1..20, multiplicity>=1, 1<=ceil(2^rm_m*multiplicity/12)<=N_AG/2, 0<=error_percent<=100\n");
        return 2;
    }
    int k = (int)((outer_bits + 11u) / 12u);
    if (k < 1 || k > n / 2) {
        fprintf(stderr, "packed outer dimension k_AG=%d must be <= N_AG/2=%d\n", k, n / 2);
        return 2;
    }
    rng_state = seed ? seed : 1;
    gf_init();
#ifdef HAVE_X86_SIMD
    have_avx2 = __builtin_cpu_supports("avx2") && !getenv("NO_SIMD");
#endif
    double t0 = now();
    enumerate_points();
    if (n > npoints) { fprintf(stderr, "N=%d exceeds affine point count %d\n", n, npoints); return 2; }

    int m = -1, cntk = 0;
    for (int ww = 0; ww < WLIM; ++ww) if (is_member(ww) && ++cntk == k) { m = ww; break; }
    if (m < 0 || m >= n) { fprintf(stderr, "m=%d must be < N\n", m); return 2; }
    { int c = 0; for (int ww = 0; ww < WLIM; ++ww) { c += is_member(ww); ell_[ww] = c; } }

    gf *Y = malloc((size_t)n * sizeof(gf)), *X = malloc((size_t)n * sizeof(gf));
    for (int i = 0; i < n; ++i) { X[i] = px[i]; Y[i] = py[i]; }
    int *use = malloc((size_t)n * sizeof(int)), nu = 0;
    for (int i = 0; i < n; ++i) if (X[i]) use[nu++] = i;

    /* choose (s, l) */
    long bestcost = -1; int bs = 1, bl = 1; long bestdelta = 0; int bt = -1;
    if (S == 0 || L == 0) {
        long maxt = -1; int ms = 1, ml = 1; long mdelta = 0;
        for (int s = (S ? S : 1); s <= (S ? S : 3); ++s)
            for (int l = (L ? L : 1); l <= (L ? L : 12); ++l) {
                long C = (long)nu * s * (s + 1) / 2, Dl = min_delta(C, m, l);
                if (Dl < 0) continue;
                int tmax = nu - (int)(Dl / s) - 1;
                long cost = C * 25L * (l + 1) * (l + 1);
                if (tmax >= radius && (bestcost < 0 || cost < bestcost)) { bestcost = cost; bs = s; bl = l; bestdelta = Dl; bt = tmax; }
                if (tmax > maxt) { maxt = tmax; ms = s; ml = l; mdelta = Dl; }
            }
        if (bestcost < 0) { bs = ms; bl = ml; bestdelta = mdelta; bt = (int)maxt; }
        S = bs; L = bl;
    } else {
        long C = (long)nu * S * (S + 1) / 2;
        bestdelta = min_delta(C, m, L);
        bt = nu - (int)(bestdelta / S) - 1;
    }

    gf *c = calloc((size_t)n, sizeof(gf)), *r = calloc((size_t)n, sizeof(gf));
    gf *e = calloc((size_t)n, sizeof(gf)), *ehat = calloc((size_t)n, sizeof(gf));
    int *perm = malloc((size_t)n * sizeof(int));
    gf *fcoef = calloc((size_t)m + 1, sizeof(gf));
    int8_t *outer_code = malloc(outer_bits);
    if (!c || !r || !e || !ehat || !perm || !fcoef || !outer_code) {
        fprintf(stderr, "allocation failed\n"); return 3;
    }
    uint32_t original_message = rnd32() & ((1u << (rm_m + 1)) - 1u);
    rm_repeat_encode(original_message, rm_m, multiplicity, outer_code);
    size_t sym = 0;
    for (int ww = 0; ww <= m && sym < (outer_bits + 11u) / 12u; ++ww) {
        if (!is_member(ww)) continue;
        gf v = 0;
        for (int b = 0; b < 12 && sym * 12u + (size_t)b < outer_bits; ++b)
            if (outer_code[sym * 12u + (size_t)b] < 0) v |= (gf)(1u << b);
        fcoef[ww] = v;
        ++sym;
    }
    if (sym != (outer_bits + 11u) / 12u) {
        fprintf(stderr, "internal: not enough AG basis positions\n"); return 3;
    }
    for (int i = 0; i < n; ++i) perm[i] = i;
    eval_code(c, fcoef, m, X, Y, n);
    memcpy(r, c, (size_t)n * sizeof(gf));
    shuffle_int(perm, n);
    for (int z = 0; z < w; ++z) {
        int p = perm[z];
        gf delta = (gf)(1 + rnd32() % (Q - 1));
        e[p] = delta; r[p] ^= delta;
    }
    int errs_used = 0;
    for (int q = 0; q < nu; ++q) if (e[use[q]]) ++errs_used;

    printf("Outer code: repeated RM(1,%d), multiplicity=%d, information=%d bits, binary length=%zu\n",
           rm_m, multiplicity, rm_m + 1, outer_bits);
    printf("Outer message: 0x%X\n", original_message);
    printf("Packed GF(4096) symbols: k_AG=%d (last symbol padded with zero bits if needed)\n", k);
    printf("Effective binary rate: %.8f\n", (double)(rm_m + 1) / (12.0 * n));
    printf("Curve: y^64+y=x^5 over GF(4096), genus %d, affine points=%d (+ Q_inf)\n", GENUS, npoints);
    printf("Inner AG code: C_L(D,%d Q_inf), k=%d, N=%d (q-ary rate=%.3f); designed distance >= %d\n",
           m, k, n, (double)k / n, n - m);
    printf("list decoder: s=%d, l=%d, interpolation points used=%d (x != 0), predicted Delta=%ld,\n"
           "              list-decoding radius guaranteed up to t=%d (%.1f%%), target radius=%d\n",
           S, L, nu, bestdelta, bt, 100.0 * bt / n, radius);
    printf("injected error weight=%d (on used points: %d), seed=%u, SIMD=%s\n", w, errs_used, seed, have_avx2 ? "avx2" : "off");
#ifdef _OPENMP
    printf("threads=%d\n", omp_get_max_threads());
#endif
    double t1 = now();

    QPoly Qp;
    interpolate(r, X, Y, use, nu, m, S, L, bestdelta, &Qp);
    double t2 = now();
    int Delta = (int)Qp.wdeg;
    int tg = nu - Delta / S - 1;
    printf("interpolation: weighted degree Delta=%d, guaranteed t=%d\n", Delta, tg);

    /* ------------------------------ root finding */
    int tau = m / WTY + 1;
    int T = (L + 1) * tau + 128;
    int dj[5];
    for (int j = 0; j < 5; ++j) dj[j] = m >= WTX * j ? (m - WTX * j) / WTY : -1;

    int i0 = 0;
    while (i0 < npoints && !px[i0]) ++i0;
    gf y0 = py[i0], xs[5]; int nx = 0;
    for (int p = 0; p < npoints && nx < 5; ++p) if (py[p] == y0) xs[nx++] = px[p];
    if (nx != 5) { fprintf(stderr, "internal: y0 fibre has %d points\n", nx); return 3; }

    gf *Xs[5][5];
    for (int s = 0; s < 5; ++s)
        for (int j = 0; j < 5; ++j) Xs[s][j] = malloc((size_t)T * sizeof(gf));
    for (int s = 0; s < 5; ++s) make_X(xs[s], Xs[s], T);

    int Dn = Qp.nq;
    gf *tq[MAXD];
    for (int cc = 0; cc < Dn; ++cc) {
        tq[cc] = calloc((size_t)T, sizeof(gf));
        taylor(Qp.q[cc].c, Qp.q[cc].len, y0, tq[cc], T);
    }
    RR rr[5];
    int allroots_ok = 1;
    #pragma omp parallel for schedule(dynamic, 1)
    for (int s = 0; s < 5; ++s) {
        gf **P = malloc((size_t)(L + 1) * sizeof(gf *));
        gf *tmp = malloc((size_t)T * sizeof(gf));
        for (int a = 0; a <= L; ++a) {
            P[a] = calloc((size_t)T, sizeof(gf));
            for (int j = 0; j < 5; ++j) {
                ser_mul(tmp, tq[a * 5 + j], Xs[s][j], T);
                for (int t = 0; t < T; ++t) P[a][t] ^= tmp[t];
            }
        }
        memset(&rr[s], 0, sizeof(RR));
        rr[s].L = L; rr[s].tau = tau; rr[s].series = calloc((size_t)tau, sizeof(gf));
        rr_rec(&rr[s], 0, P, T);
        for (int a = 0; a <= L; ++a) free(P[a]);
        free(P); free(tmp);
    }
    printf("series roots per point:");
    for (int s = 0; s < 5; ++s) {
        printf(" %d", rr[s].nroots);
        if (rr[s].overflow || rr[s].precfail) allroots_ok = 0;
    }
    printf("%s\n", allroots_ok ? "" : "   (WARNING: root search lost precision or overflowed)");
    double t3 = now();

    /* ------------------------------ combine the 5 series into functions */
    gf V[5][10];
    for (int s = 0; s < 5; ++s) {
        gf pw = 1;
        for (int j = 0; j < 5; ++j) { V[s][j] = pw; pw = gm(pw, xs[s]); }
        for (int j = 0; j < 5; ++j) V[s][5 + j] = (s == j);
    }
    for (int col = 0; col < 5; ++col) {              /* Gauss-Jordan */
        int pv = col; while (!V[pv][col]) ++pv;
        for (int j = 0; j < 10; ++j) { gf t = V[col][j]; V[col][j] = V[pv][j]; V[pv][j] = t; }
        gf iv = ginv(V[col][col]);
        for (int j = 0; j < 10; ++j) V[col][j] = gm(V[col][j], iv);
        for (int s = 0; s < 5; ++s) if (s != col && V[s][col]) {
            gf f = V[s][col];
            for (int j = 0; j < 10; ++j) V[s][j] ^= gm(f, V[col][j]);
        }
    }
    gf Vinv[5][5];
    for (int j = 0; j < 5; ++j) for (int s = 0; s < 5; ++s) Vinv[j][s] = V[j][5 + s];

    gf *y0pw = malloc((size_t)(tau + 1) * sizeof(gf)); y0pw[0] = 1;
    for (int i = 1; i <= tau; ++i) y0pw[i] = gm(y0pw[i - 1], y0);

    int nlist = 0;
    gf *list[MAXLIST]; int listdist[MAXLIST];
    long ncombo = 1;
    for (int s = 0; s < 5; ++s) ncombo *= rr[s].nroots;
    gf *cch = malloc((size_t)5 * tau * sizeof(gf)), *acc = malloc((size_t)5 * tau * sizeof(gf));
    gf *cr = malloc((size_t)n * sizeof(gf));
    for (long combo = 0; combo < ncombo; ++combo) {
        int pick[5]; long cc = combo;
        for (int s = 0; s < 5; ++s) { pick[s] = (int)(cc % rr[s].nroots); cc /= rr[s].nroots; }
        memset(cch, 0, (size_t)5 * tau * sizeof(gf));
        memset(acc, 0, (size_t)5 * tau * sizeof(gf));
        int good = 1;
        for (int i = 0; i < tau && good; ++i) {
            gf rhs[5], cv[5];
            for (int s = 0; s < 5; ++s) rhs[s] = rr[s].roots[pick[s]][i] ^ acc[s * tau + i];
            for (int j = 0; j < 5; ++j) {
                gf sacc = 0;
                for (int s = 0; s < 5; ++s) sacc ^= gm(Vinv[j][s], rhs[s]);
                cv[j] = sacc;
                cch[j * tau + i] = sacc;
                if (sacc && i > dj[j]) { good = 0; break; }
            }
            if (!good) break;
            for (int j = 0; j < 5; ++j) {
                if (!cv[j]) continue;
                const gf *row = MUL[cv[j]];
                for (int s = 0; s < 5; ++s) {
                    const gf *Xp = Xs[s][j];
                    gf *ac = acc + s * tau;
                    for (int i2 = i + 1; i2 < tau; ++i2) ac[i2] ^= row[Xp[i2 - i]];
                }
            }
        }
        if (!good) continue;
        gf *fc = calloc((size_t)m + 1, sizeof(gf));
        for (int j = 0; j < 5; ++j)
            for (int l = 0; l <= dj[j]; ++l) {
                gf sacc = 0;
                for (int i = l; i <= dj[j]; ++i)
                    if (((i & l) == l) && cch[j * tau + i]) sacc ^= gm(cch[j * tau + i], y0pw[i - l]);
                if (sacc) fc[WTY * l + WTX * j] = sacc;
            }
        eval_code(cr, fc, m, X, Y, n);
        int dist = 0;
        for (int i = 0; i < n; ++i) if (cr[i] != r[i]) ++dist;
        if (dist <= radius && nlist < MAXLIST) { list[nlist] = fc; listdist[nlist++] = dist; }
        else free(fc);
    }
    double t4 = now();

    printf("time: setup %.2fs, interpolation %.2fs, series roots %.2fs, combine %.2fs (total %.2fs)\n",
           t1 - t0, t2 - t1, t3 - t2, t4 - t3, t4 - t0);
    printf("candidates tested: %ld, list size (distance <= %d): %d\n", ncombo, radius, nlist);
    int truth = -1, best = -1;
    for (int q = 0; q < nlist; ++q) {
        int same = 1;
        for (int ww = 0; ww <= m; ++ww) if (list[q][ww] != fcoef[ww]) { same = 0; break; }
        if (same) truth = q;
        if (best < 0 || listdist[q] < listdist[best]) best = q;
        if (q < 10) printf("  list[%d]: distance %d%s\n", q, listdist[q], same ? "   <- transmitted codeword" : "");
    }
    if (nlist > 10) printf("  ... (%d more)\n", nlist - 10);
    printf("TRANSMITTED AG CODEWORD IN LIST: %s\n", truth >= 0 ? "PASS" : "FAIL");
    int rm_best = -1, rm_best_mismatch = INT_MAX;
    uint32_t rm_decoded = 0;
    int32_t rm_metric = -1;
    for (int q = 0; q < nlist; ++q) {
        uint32_t candidate_message = 0;
        int32_t candidate_metric = 0;
        int mismatch = rm_candidate_check(list[q], m, rm_m, multiplicity,
                                          outer_bits, &candidate_message, &candidate_metric);
        if (mismatch >= 0 &&
            (rm_best < 0 || mismatch < rm_best_mismatch ||
             (mismatch == rm_best_mismatch && candidate_metric > rm_metric))) {
            rm_best = q;
            rm_best_mismatch = mismatch;
            rm_decoded = candidate_message;
            rm_metric = candidate_metric;
        }
    }
    if (rm_best >= 0) {
        printf("Outer RM decoded message: 0x%X\n", rm_decoded);
        printf("Outer RM consistency mismatches: %d / %zu bits; FWHT metric=%d\n",
               rm_best_mismatch, outer_bits, rm_metric);
        printf("END-TO-END RESULT: %s\n", rm_decoded == original_message ? "PASS" : "FAIL");
    } else {
        printf("END-TO-END RESULT: NO AG LIST CANDIDATE\n");
    }
    int ehat_mismatch = -1;
    if (best >= 0) {
        eval_code(cr, list[best], m, X, Y, n);
        int mismatch = 0;
        for (int i = 0; i < n; ++i) { ehat[i] = r[i] ^ cr[i]; if (ehat[i] != e[i]) ++mismatch; }
        ehat_mismatch = mismatch;
        printf("closest list member: distance %d, error-vector differing coordinates=%d\n", listdist[best], mismatch);
        FILE *fp = fopen("recovered_error.txt", "w");
        if (fp) {
            for (int i = 0; i < n; ++i) fprintf(fp, "%d %03x %03x\n", i, ehat[i], e[i]);
            fclose(fp);
            printf("wrote recovered_error.txt (index recovered_E original_E, closest list member)\n");
        }
    }
    int e2e = (rm_best >= 0 && rm_decoded == original_message);
    printf("SUMMARY N=%d k=%d w=%d err_rate=%.2f%% guaranteed_t=%d s=%d l=%d list=%d ag_codeword=%s rm_message=%s error_vector_diff=%d time=%.2fs result=%s\n",
           n, k, w, 100.0 * w / n, bt, S, L, nlist,
           truth >= 0 ? "PASS" : "FAIL",
           rm_best >= 0 ? (e2e ? "PASS" : "FAIL") : "NONE",
           ehat_mismatch, t4 - t0, e2e ? "PASS" : "FAIL");
    free(outer_code);
    return (truth >= 0 && e2e) ? 0 : 1;
}
