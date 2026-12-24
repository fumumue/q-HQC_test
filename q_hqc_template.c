/*
 * q_hqc_template.c  --  q-ary HQC template (toy, NOT secure)
 *
 * Layers (replace [3] to build another q-ary HQC):
 *   [1] GF(2^12) tables                    gf_mul / gf_inv / gf_pow
 *   [2] ring GF(q)[X]/(X^n-1)              ring_mul (sparse-aware), samplers
 *   [3] inner code (struct qcode)          encode() / decode()   <-- replace me
 *         one-point AG code on  y^64+y=x^5 over GF(4096)  (genus 126, 20224 affine points)
 *         basis: the k lowest-weight monomials x^i y^j (weights 64i+5j, i<5),
 *         decoder: Guruswami-Sudan list decoder (multiplicity s, z-degree l) from
 *         cab_ag_list_decoder.c (Kotter-type interpolation over F[y]-module basis 1,x..x^4,
 *         Roth-Ruckenstein on 5 power-series points, AVX2 kernels, OpenMP).
 *         The 64 points with x=0 are NOT used as code positions (y is ramified there).
 *         Max length N = 20160.
 *   [4] HQC layer                          keygen / encrypt / decrypt
 *         s = x + h*y,  u = r1 + h*r2,  v = C(m) + s*r2 + e
 *         t = v - u*y = C(m) + (x*r2 + y*r1 + e)   ->  decode(t) = m
 *
 * Decoding radius = tbound = wx*wr2 + wy*wr1 + we (worst case weight of E);
 * (s,l) are chosen automatically as the cheapest pair reaching that radius
 * (override with --s / --l).  If the radius cannot be reached a warning is printed.
 *
 * Build:  gcc -O2 -march=native -fopenmp -o q_hqc_template q_hqc_template.c -lm
 *         (-march=native / -fopenmp optional; AVX2 is detected at run time)
 */
#define _POSIX_C_SOURCE 200809L
#include <math.h>
#include <stdint.h>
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

/* ===================== [1] field GF(2^12) ===================== */
#define GF_BITS 12
#define QF (1 << GF_BITS)
#define MASK (QF - 1)
#define GF_POLY 0x1053 /* x^12+x^6+x^4+x+1, primitive */

typedef uint16_t gf;
static gf EXP[2 * QF];
static uint16_t LOGT[QF];

static void gf_init(void) {
    uint32_t x = 1;
    for (int i = 0; i < QF - 1; i++) {
        if (i > 0 && x == 1) { fprintf(stderr, "GF_POLY not primitive\n"); exit(1); }
        EXP[i] = (gf)x; LOGT[x] = (uint16_t)i;
        x <<= 1; if (x & QF) x ^= GF_POLY;
    }
    if (x != 1) { fprintf(stderr, "GF_POLY not primitive\n"); exit(1); }
    for (int i = QF - 1; i < 2 * QF; i++) EXP[i] = EXP[i - (QF - 1)];
}
static inline gf gf_mul(gf a, gf b) { return (a && b) ? EXP[LOGT[a] + LOGT[b]] : 0; }
static inline gf gf_inv(gf a) { return a ? EXP[(QF - 1) - LOGT[a]] : 0; }
static inline gf gf_div(gf a, gf b) { return (a && b) ? EXP[LOGT[a] + (QF - 1) - LOGT[b]] : 0; }
static gf gf_pow(gf a, unsigned e) {
    if (e == 0) return 1;
    if (!a) return 0;
    return EXP[(uint64_t)LOGT[a] * e % (QF - 1)];
}

static uint32_t rng_state = 1;
static uint32_t rnd32(void) { rng_state ^= rng_state << 13; rng_state ^= rng_state >> 17; rng_state ^= rng_state << 5; return rng_state; }
static gf rndgf(void) { return (gf)(rnd32() & MASK); }
static gf rndgf_nz(void) { return (gf)(1 + rnd32() % (QF - 1)); }

/* ===================== [2] ring GF(q)[X]/(X^n-1) ===================== */
static int weightv(int n, const gf *v) { int w = 0; for (int i = 0; i < n; i++) w += v[i] != 0; return w; }
static void vadd(int n, gf *r, const gf *a, const gf *b) { for (int i = 0; i < n; i++) r[i] = a[i] ^ b[i]; }

/* r = a*b, cost O(n * min(nnz(a), nnz(b))) */
static void ring_mul(int n, gf *r, const gf *a, const gf *b) {
    /* Keep a negative int from becoming a huge size_t in calloc(). */
    if (n <= 0) {
        fprintf(stderr, "ring_mul: invalid vector length %d\\n", n);
        exit(1);
    }
    int na = weightv(n, a), nb = weightv(n, b);
    const gf *sp = (na <= nb) ? a : b, *dn = (na <= nb) ? b : a;
    gf *t = calloc((size_t)n, sizeof(*t));
    if (!t) { fprintf(stderr, "alloc failed\n"); exit(1); }
    for (int p = 0; p < n; p++) {
        if (!sp[p]) continue;
        unsigned lg = LOGT[sp[p]];
        for (int i = 0; i < n - p; i++) if (dn[i]) t[i + p] ^= EXP[LOGT[dn[i]] + lg];
        for (int i = n - p; i < n; i++) if (dn[i]) t[i + p - n] ^= EXP[LOGT[dn[i]] + lg];
    }
    memcpy(r, t, (size_t)n * sizeof(gf));
    free(t);
}
/* exactly w nonzero entries at distinct positions */
static void sample_fixed(int n, gf *v, int w) {
    memset(v, 0, (size_t)n * sizeof(gf));
    for (int k = 0; k < w;) { int p = (int)(rnd32() % (uint32_t)n); if (v[p]) continue; v[p] = rndgf_nz(); k++; }
}
static void sample_dense(int n, gf *v) { for (int i = 0; i < n; i++) v[i] = rndgf(); }
static void print_vec_brief(const char *name, int n, const gf *v) {
    printf("%-4s symbol-weight=%5d  nonzero: ", name, weightv(n, v));
    int shown = 0;
    for (int i = 0; i < n; i++) if (v[i]) { printf("[%d]=%03x ", i, v[i]); if (++shown >= 8) { printf("..."); break; } }
    if (!shown) printf("(all zero)");
    printf("\n");
}
static void print_vec_full(const char *name, int n, const gf *v) {
    printf("%s[%d] =", name, n);
    for (int i = 0; i < n; ++i) {
        if ((i % 12) == 0) printf("\n  ");
        printf("%03x%s", v[i], (i + 1 == n || (i % 12) == 11) ? "" : " ");
    }
    printf("\n");
}

/* ===================== curve y^64+y=x^5 over GF(4096) (needs GF_BITS=12) ===================== */
static gf Mcol[12];
static void build_matrix(void) { for (int i = 0; i < 12; i++) Mcol[i] = gf_pow((gf)(1u << i), 64) ^ (gf)(1u << i); }
static int solve_L(gf c, gf *y0, gf kbasis[12], int *kdim) {
    int A[12][13];
    for (int r = 0; r < 12; r++) { for (int cc = 0; cc < 12; cc++) A[r][cc] = (Mcol[cc] >> r) & 1; A[r][12] = (c >> r) & 1; }
    int pivcol[12]; for (int i = 0; i < 12; i++) pivcol[i] = -1;
    int row = 0;
    for (int col = 0; col < 12 && row < 12; col++) {
        int piv = -1; for (int r = row; r < 12; r++) if (A[r][col]) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != row) for (int cc = 0; cc < 13; cc++) { int t = A[row][cc]; A[row][cc] = A[piv][cc]; A[piv][cc] = t; }
        for (int r = 0; r < 12; r++) if (r != row && A[r][col]) for (int cc = 0; cc < 13; cc++) A[r][cc] ^= A[row][cc];
        pivcol[row] = col; row++;
    }
    int rank = row;
    for (int r = rank; r < 12; r++) if (A[r][12]) return 0;
    int is_piv[12] = {0}; for (int r = 0; r < rank; r++) is_piv[pivcol[r]] = 1;
    gf y0v = 0; for (int r = 0; r < rank; r++) if (A[r][12]) y0v |= (1u << pivcol[r]);
    *y0 = y0v;
    int kd = 0;
    for (int f = 0; f < 12; f++) {
        if (is_piv[f]) continue;
        gf kv = (1u << f);
        for (int r = 0; r < rank; r++) if (A[r][f]) kv ^= (1u << pivcol[r]);
        kbasis[kd++] = kv;
    }
    *kdim = kd;
    return 1;
}
#define MAX_POINTS 20300
static gf PX[MAX_POINTS], PY[MAX_POINTS];
static int NPOINTS = 0;
static void enumerate_curve_points(int limit) {
    build_matrix();
    if (limit > MAX_POINTS) limit = MAX_POINTS;
    for (int x0 = 0; x0 < QF && NPOINTS < limit; x0++) {
        gf y0; gf kb[12]; int kd;
        if (!solve_L(gf_pow((gf)x0, 5), &y0, kb, &kd)) continue;
        for (int m = 0; m < (1 << kd) && NPOINTS < limit; m++) {
            gf yv = y0;
            for (int b = 0; b < kd; b++) if ((m >> b) & 1) yv ^= kb[b];
            PX[NPOINTS] = (gf)x0; PY[NPOINTS] = yv; NPOINTS++;
        }
    }
}

/* ===================== [3] AG code: Guruswami-Sudan list decoder (from cab_ag_list_decoder.c) ===================== */
#define AQ 4096
#define WTX 64
#define WTY 5
#define GENUS 126
#define WLIM 200000
#define MAXL1 16
#define MAXD (5 * MAXL1)
#define MAXS 4
#define MAXLIST 512
static gf (*MUL)[AQ];
static inline gf gm(gf a, gf b) { return gf_mul(a, b); }
static inline gf ginv(gf a) { return gf_inv(a); }
static inline gf gpow4(gf a) { gf s = gm(a, a); return gm(s, s); }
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
        for (int v = 0; v < nv; ++v) {
            __m256i a = _mm256_xor_si256(mulv(acc[v], T, m0f), _mm256_loadu_si256((const __m256i *)(rw + 16 * v)));
            acc[v] = a;
            /* Do not form quo - Dp when t == 0: that pointer is outside the object. */
            if (t >= 1) {
                gf *qo = quo + (size_t)(t - 1) * Dp;
                _mm256_storeu_si256((__m256i *)(qo + 16 * v), a);
            }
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
    int *cnt = calloc(AQ + 1, sizeof(int)), *ord = malloc((size_t)nu * sizeof(int));
    for (int q = 0; q < nu; ++q) cnt[Y[use[q]] + 1]++;
    for (int v = 0; v < AQ; ++v) cnt[v + 1] += cnt[v];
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
        if (ln < 0) {
            fprintf(stderr, "interpolate: negative polynomial length (%d)\\n", ln);
            exit(3);
        }
        while (ln > 0 && !B[im].c[(size_t)(ln - 1) * Dp + c]) --ln;
        size_t ncoeff = ln > 0 ? (size_t)ln : 1u;
        if (ncoeff > SIZE_MAX / sizeof(gf)) {
            fprintf(stderr, "interpolate: polynomial allocation size overflow\\n");
            exit(3);
        }
        res->q[c].len = ln; res->q[c].cap = ln;
        res->q[c].c = malloc(ncoeff * sizeof(*res->q[c].c));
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
    for (int c = 0; c < AQ; ++c) {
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


/* ---------- list decoder as a function (body of main() of cab_ag_list_decoder.c) ---------- */
static int ag_ready = 0;
static void ag_init(void) {
    if (ag_ready) return;
    MUL = malloc((size_t)AQ * AQ * sizeof(gf));
    if (!MUL) { fprintf(stderr, "alloc failed\n"); exit(2); }
    for (int a = 0; a < AQ; ++a) { MUL[a][0] = 0; for (int b = 1; b < AQ; ++b) MUL[a][b] = gf_mul((gf)a, (gf)b); }
    { int c = 0; for (int ww = 0; ww < WLIM; ++ww) { c += is_member(ww); ell_[ww] = c; } }
#ifdef HAVE_X86_SIMD
    have_avx2 = __builtin_cpu_supports("avx2") && !getenv("NO_SIMD");
#endif
    ag_ready = 1;
}

/* all codewords within distance <= radius of r (points X,Y all have x != 0).
 * list[i] = coefficient array indexed by monomial weight (size m+1), malloc'd.  returns list size or -1 */
static int ag_list_decode(const gf *r, const gf *X, const gf *Y, int n, int m, int S, int L, long bound,
                          int radius, gf **list, int *listdist, int maxlist) {
    int *use = malloc((size_t)n * sizeof(int));
    for (int i = 0; i < n; ++i) use[i] = i;
    QPoly Qp;
    interpolate(r, X, Y, use, n, m, S, L, bound, &Qp);
    free(use);

    int tau = m / WTY + 1;
    int T = (L + 1) * tau + 128;
    int dj[5];
    for (int j = 0; j < 5; ++j) dj[j] = m >= WTX * j ? (m - WTX * j) / WTY : -1;

    /* fibre over y0 = y(P_0): the 5 x with x^5 = y0^64 + y0 */
    gf y0 = Y[0], xs[5]; int nx = 0;
    { gf c5 = gf_pow(X[0], 5);
      for (int xv = 1; xv < AQ && nx < 5; ++xv) if (gf_pow((gf)xv, 5) == c5) xs[nx++] = (gf)xv; }
    if (nx != 5) { fprintf(stderr, "internal: y0 fibre has %d points\n", nx); return -1; }

    gf *Xs[5][5];
    for (int s = 0; s < 5; ++s) for (int j = 0; j < 5; ++j) Xs[s][j] = malloc((size_t)T * sizeof(gf));
    for (int s = 0; s < 5; ++s) make_X(xs[s], Xs[s], T);

    int Dn = Qp.nq;
    gf *tq[MAXD];
    for (int cc = 0; cc < Dn; ++cc) {
        tq[cc] = calloc((size_t)T, sizeof(gf));
        taylor(Qp.q[cc].c, Qp.q[cc].len, y0, tq[cc], T);
    }
    RR rr[5];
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

    /* combine the 5 series into functions */
    gf V[5][10];
    for (int s = 0; s < 5; ++s) {
        gf pw = 1;
        for (int j = 0; j < 5; ++j) { V[s][j] = pw; pw = gm(pw, xs[s]); }
        for (int j = 0; j < 5; ++j) V[s][5 + j] = (s == j);
    }
    for (int col = 0; col < 5; ++col) {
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
        if (dist <= radius && nlist < maxlist) { list[nlist] = fc; listdist[nlist++] = dist; }
        else free(fc);
    }
    /* cleanup */
    free(cch); free(acc); free(cr); free(y0pw);
    for (int s = 0; s < 5; ++s) {
        for (int i = 0; i < rr[s].nroots; ++i) free(rr[s].roots[i]);
        free(rr[s].series);
        for (int j = 0; j < 5; ++j) free(Xs[s][j]);
    }
    for (int cc = 0; cc < Dn; ++cc) free(tq[cc]);
    for (int cc = 0; cc < Qp.nq; ++cc) free(Qp.q[cc].c);
    return nlist;
}

/* choose (s,l): cheapest pair reaching `radius`; else the pair with the largest radius */
static int ag_plan(int nu, int m, int radius, int S, int L, int *bs, int *bl, long *bdelta, int *bt) {
    long bestcost = -1, bestdelta = 0; int bestS = 1, bestL = 1, tbest = -1;
    if (S == 0 || L == 0) {
        long maxt = -1, mdelta = 0; int ms = 1, ml = 1;
        for (int s = (S ? S : 1); s <= (S ? S : 3); ++s)
            for (int l = (L ? L : 1); l <= (L ? L : 12); ++l) {
                long C = (long)nu * s * (s + 1) / 2, Dl = min_delta(C, m, l);
                if (Dl < 0) continue;
                int tmax = nu - (int)(Dl / s) - 1;
                long cost = C * 25L * (l + 1) * (l + 1);
                if (tmax >= radius && (bestcost < 0 || cost < bestcost)) { bestcost = cost; bestS = s; bestL = l; bestdelta = Dl; tbest = tmax; }
                if (tmax > maxt) { maxt = tmax; ms = s; ml = l; mdelta = Dl; }
            }
        if (bestcost < 0) { if (maxt < 0) return 0; bestS = ms; bestL = ml; bestdelta = mdelta; tbest = (int)maxt; }
    } else {
        long C = (long)nu * S * (S + 1) / 2;
        bestdelta = min_delta(C, m, L);
        if (bestdelta < 0) return 0;
        bestS = S; bestL = L; tbest = nu - (int)(bestdelta / S) - 1;
    }
    *bs = bestS; *bl = bestL; *bdelta = bestdelta; *bt = tbest;
    return 1;
}

/* ===================== inner code interface ===================== */
typedef struct qcode qcode;
struct qcode {
    const char *name;
    int n, k;
    void *ctx;
    void (*encode)(const qcode *, const gf *m, gf *cw);
    /* returns 1 and fills m if a unique closest codeword within the radius exists; *score = agreement */
    int (*decode)(const qcode *, const gf *rx, gf *m, int *score);
};

typedef struct {
    const gf *x, *y;   /* code positions (all x != 0), length n */
    int n, k, m;       /* m = weight of the k-th basis monomial */
    int *wts;          /* wts[j] = weight of basis monomial j (x^{w_j} y^{w_i}) */
    int radius, S, L, tg;
    long delta;
} cab_ctx;

static int cab_setup(cab_ctx *c, const gf *x, const gf *y, int n, int k, int radius, int S, int L) {
    ag_init();
    c->x = x; c->y = y; c->n = n; c->k = k; c->radius = radius;
    c->wts = malloc((size_t)k * sizeof(int));
    int cnt = 0;
    for (int w = 0; w < WLIM && cnt < k; ++w) if (is_member(w)) c->wts[cnt++] = w;
    if (cnt != k) return 0;
    c->m = c->wts[k - 1];
    if (c->m >= n) { fprintf(stderr, "weight m=%d of the last basis element must be < N=%d (reduce k or raise N)\n", c->m, n); return 0; }
    if (!ag_plan(n, c->m, radius, S, L, &c->S, &c->L, &c->delta, &c->tg)) { fprintf(stderr, "no feasible (s,l)\n"); return 0; }
    if (c->tg < radius)
        fprintf(stderr, "warning: guaranteed list radius %d < tbound %d (raise N, lower k, or give --s/--l)\n", c->tg, radius);
    return 1;
}
static void cab_encode(const qcode *c, const gf *msg, gf *cw) {
    const cab_ctx *x = c->ctx;
    gf *f = calloc((size_t)x->m + 1, sizeof(gf));
    for (int j = 0; j < x->k; ++j) f[x->wts[j]] = msg[j];
    eval_code(cw, f, x->m, x->x, x->y, x->n);
    free(f);
}
static int cab_decode(const qcode *c, const gf *rx, gf *msg, int *score) {
    const cab_ctx *x = c->ctx;
    gf *list[MAXLIST]; int dist[MAXLIST];
    int nl = ag_list_decode(rx, x->x, x->y, x->n, x->m, x->S, x->L, x->delta, x->radius, list, dist, MAXLIST);
    if (nl < 0) {
        fprintf(stderr, "CAB list decoder reported an internal error\n");
        return 0;
    }
    int ok = 0, best = -1, ties = 0;
    for (int q = 0; q < nl; ++q) {
        if (best < 0 || dist[q] < dist[best]) { best = q; ties = 0; }
        else if (dist[q] == dist[best]) ties++;
    }
    if (best >= 0 && !ties) {
        for (int j = 0; j < x->k; ++j) msg[j] = list[best][x->wts[j]];
        *score = x->n - dist[best]; ok = 1;
    }
    for (int q = 0; q < nl; ++q) free(list[q]);
    return ok;
}

/* ===================== [4] HQC layer ===================== */
typedef struct { int n, wh, wx, wy, wr1, wr2, we; } hqc_params; /* wh==0 -> dense h */
typedef struct { gf *h, *s; } hqc_pk;
typedef struct { gf *x, *y; } hqc_sk;
typedef struct { gf *u, *v; } hqc_ct;

static gf *vnew(int n) { gf *p = calloc((size_t)n, sizeof(gf)); if (!p) { fprintf(stderr, "alloc failed\n"); exit(1); } return p; }

static void hqc_keygen(const hqc_params *P, hqc_pk *pk, hqc_sk *sk) {
    int n = P->n;
    pk->h = vnew(n); pk->s = vnew(n); sk->x = vnew(n); sk->y = vnew(n);
    if (P->wh) sample_fixed(n, pk->h, P->wh); else sample_dense(n, pk->h);
    sample_fixed(n, sk->x, P->wx); sample_fixed(n, sk->y, P->wy);
    gf *t = vnew(n);
    ring_mul(n, t, pk->h, sk->y); vadd(n, pk->s, sk->x, t);   /* s = x + h*y */
    free(t);
}
/* optionally returns the true error E = x*r2 + y*r1 + e for diagnostics (may be NULL) */
static void hqc_encrypt(const hqc_params *P, const qcode *C, const hqc_pk *pk,
                        const gf *m, hqc_ct *ct, gf *r1_diag, gf *r2_diag, gf *e_diag) {
    /* This is a public-key operation: it receives pk, never the secret key. */
    int n = P->n;
    gf *r1 = vnew(n), *r2 = vnew(n), *e = vnew(n), *t = vnew(n), *cw = vnew(n);
    sample_fixed(n, r1, P->wr1); sample_fixed(n, r2, P->wr2); sample_fixed(n, e, P->we);
    ct->u = vnew(n); ct->v = vnew(n);
    ring_mul(n, t, pk->h, r2); vadd(n, ct->u, r1, t);          /* u = r1 + h*r2 */
    ring_mul(n, t, pk->s, r2);                                  /* s*r2 */
    C->encode(C, m, cw);
    for (int i = 0; i < n; i++) ct->v[i] = cw[i] ^ t[i] ^ e[i]; /* v = C(m) + s*r2 + e */
    /* Optional test harness outputs; they are not part of the ciphertext. */
    if (r1_diag) memcpy(r1_diag, r1, (size_t)n * sizeof(gf));
    if (r2_diag) memcpy(r2_diag, r2, (size_t)n * sizeof(gf));
    if (e_diag)  memcpy(e_diag,  e,  (size_t)n * sizeof(gf));
    free(r1); free(r2); free(e); free(t); free(cw);
}
static int hqc_decrypt(const hqc_params *P, const qcode *C, const hqc_sk *sk, const hqc_ct *ct, gf *m_out, int *score) {
    int n = P->n;
    gf *t = vnew(n), *uy = vnew(n);
    ring_mul(n, uy, ct->u, sk->y); vadd(n, t, ct->v, uy);       /* t = v - u*y */
    int ok = C->decode(C, t, m_out, score);
    free(t); free(uy);
    return ok;
}
static void hqc_free(hqc_pk *pk, hqc_sk *sk, hqc_ct *ct) {
    if (pk) { free(pk->h); free(pk->s); }
    if (sk) { free(sk->x); free(sk->y); }
    if (ct) { free(ct->u); free(ct->v); }
}

/* ===================== CLI ===================== */
static void usage(const char *prog) {
    printf(
      "Usage: %s [options]\n"
      "  --seed N      RNG seed (default: time)\n"
      "  --N N         code length 2..20160 (default 150)\n"
      "  --k K         code dimension (default 2); basis = K lowest-weight monomials x^i y^j of C_ab\n"
      "  --wkey N      weight of x,y,r1,r2 (default 3)\n"
      "  --wx/--wy/--wr1/--wr2 N   individual weights (override --wkey)\n"
      "  --we N        weight of e (default 1)\n"
      "  --wh N        weight of h; 0 = dense uniform (default 0)\n"
      "  --s N --l N   GS multiplicity / z-degree; 0 = choose automatically (default)\n"
      "  --m0 N --m1 N first two message symbols 0..4095 (aliases --r2a/--r2b; rest random)\n"
      "  --trials T    run T independent trials, print success rate (default 1)\n"
      "  --dump-vectors print complete vectors (default: abbreviated output)\n"
      "  --check-curve enumerate all curve points and verify the point count\n"
      "Legacy positional: %s [seed [N [wkey [we [s]]]]]\n", prog, prog);
}
static int parse_int_arg(const char *opt, const char *value, long lo, long hi, long *out) {
    char *end = NULL; long v;
    if (!value || !*value) { fprintf(stderr, "Missing value for %s\n", opt); return 0; }
    v = strtol(value, &end, 0);
    if (!end || *end || v < lo || v > hi) { fprintf(stderr, "Invalid value for %s: %s (allowed %ld..%ld)\n", opt, value, lo, hi); return 0; }
    *out = v; return 1;
}
#define NZERO 64 /* the points with x = 0 come first in the enumeration and are skipped */

int main(int argc, char **argv) {
    unsigned seed = (unsigned)time(NULL);
    long n_arg = 150, wkey = 3, we = 1, wh = 0, s_arg = 0, l_arg = 0, m0a = -1, m1a = -1, trials = 1, k_arg = 2;
    long wx = -1, wy = -1, wr1 = -1, wr2 = -1;
    int check_curve = 0, dump_vectors = 0, positional[5], npos = 0, named = 0;

    for (int i = 1; i < argc; i++) {
        const char *a = argv[i];
        if (!strcmp(a, "--help") || !strcmp(a, "-h")) { usage(argv[0]); return 0; }
        if (a[0] != '-') { if (npos >= 5) { fprintf(stderr, "Too many positional arguments\n"); return 2; } positional[npos++] = i; continue; }
        if (!strcmp(a, "--check-curve")) { check_curve = 1; named = 1; continue; }
        if (!strcmp(a, "--dump-vectors")) { dump_vectors = 1; named = 1; continue; }
        if (i + 1 >= argc) { fprintf(stderr, "Missing value for %s\n", a); return 2; }
        const char *v = argv[++i]; long p;
        if      (!strcmp(a, "--seed"))  { if (!parse_int_arg(a, v, 0, 0x7fffffffL, &p)) return 2; seed = (unsigned)p; }
        else if (!strcmp(a, "--N") || !strcmp(a, "--len")) { if (!parse_int_arg(a, v, 2, MAX_POINTS, &n_arg)) return 2; }
        else if (!strcmp(a, "--k"))     { if (!parse_int_arg(a, v, 1, MAX_POINTS, &k_arg)) return 2; }
        else if (!strcmp(a, "--wkey")) { if (!parse_int_arg(a, v, 0, MAX_POINTS, &wkey)) return 2; }
        else if (!strcmp(a, "--wx"))   { if (!parse_int_arg(a, v, 0, MAX_POINTS, &wx)) return 2; }
        else if (!strcmp(a, "--wy"))   { if (!parse_int_arg(a, v, 0, MAX_POINTS, &wy)) return 2; }
        else if (!strcmp(a, "--wr1"))  { if (!parse_int_arg(a, v, 0, MAX_POINTS, &wr1)) return 2; }
        else if (!strcmp(a, "--wr2"))  { if (!parse_int_arg(a, v, 0, MAX_POINTS, &wr2)) return 2; }
        else if (!strcmp(a, "--we") || !strcmp(a, "--errors")) { if (!parse_int_arg(a, v, 0, MAX_POINTS, &we)) return 2; }
        else if (!strcmp(a, "--wh") || !strcmp(a, "--h-weight")) { if (!parse_int_arg(a, v, 0, MAX_POINTS, &wh)) return 2; }
        else if (!strcmp(a, "--s"))    { if (!parse_int_arg(a, v, 0, MAXS, &s_arg)) return 2; }
        else if (!strcmp(a, "--l"))    { if (!parse_int_arg(a, v, 0, MAXL1 - 1, &l_arg)) return 2; }
        else if (!strcmp(a, "--m0") || !strcmp(a, "--r2a")) { if (!parse_int_arg(a, v, 0, MASK, &m0a)) return 2; }
        else if (!strcmp(a, "--m1") || !strcmp(a, "--r2b")) { if (!parse_int_arg(a, v, 0, MASK, &m1a)) return 2; }
        else if (!strcmp(a, "--trials")) { if (!parse_int_arg(a, v, 1, 1000000, &trials)) return 2; }
        else { fprintf(stderr, "Unknown option: %s\n", a); usage(argv[0]); return 2; }
        named = 1;
    }
    if (npos) {
        if (named) { fprintf(stderr, "Do not mix positional and named parameters\n"); return 2; }
        long *dst[] = {NULL, &n_arg, &wkey, &we, &s_arg};
        for (int j = 0; j < npos; j++) {
            long v; const char *arg = argv[positional[j]];
            if (j == 0) { if (!parse_int_arg("seed", arg, 0, 0x7fffffffL, &v)) return 2; seed = (unsigned)v; }
            else { if (!parse_int_arg("positional parameter", arg, 0, j == 4 ? MAXS : MAX_POINTS, &v)) return 2; *dst[j] = v; }
        }
    }
    if ((m0a >= 0) != (m1a >= 0)) { fprintf(stderr, "Specify both --m0 and --m1, or neither\n"); return 2; }

    hqc_params P = { (int)n_arg, (int)wh, (int)(wx >= 0 ? wx : wkey), (int)(wy >= 0 ? wy : wkey),
                     (int)(wr1 >= 0 ? wr1 : wkey), (int)(wr2 >= 0 ? wr2 : wkey), (int)we };
    int mx = P.wx; if (P.wy > mx) mx = P.wy; if (P.wr1 > mx) mx = P.wr1; if (P.wr2 > mx) mx = P.wr2;
    if (P.we > mx) mx = P.we;
    if (P.wh > mx) mx = P.wh;
    if (mx > P.n) { fprintf(stderr, "Weights must not exceed N (N=%d)\n", P.n); return 2; }
    int k = (int)k_arg;
    rng_state = seed ? seed : 1;

    gf_init();
    enumerate_curve_points(check_curve ? MAX_POINTS : P.n + NZERO);
    if (check_curve)
        printf("Curve y^64+y=x^5 over GF(4096): genus=126, points=%d (+infinity) -> %s\n\n", NPOINTS,
               NPOINTS + 1 == 20225 ? "maximal, matches Hasse-Weil-Serre" : "MISMATCH");
    if (P.n + NZERO > NPOINTS) { fprintf(stderr, "N=%d exceeds usable points (x!=0): %d\n", P.n, NPOINTS - NZERO); return 1; }
    const gf *CX = PX + NZERO, *CY = PY + NZERO;     /* code positions: x != 0 */

    int tbound = P.wx * P.wr2 + P.wy * P.wr1 + P.we; if (tbound > P.n) tbound = P.n;
    static cab_ctx cx;
    if (!cab_setup(&cx, CX, CY, P.n, k, tbound, (int)s_arg, (int)l_arg)) return 2;
    qcode C = { "C_ab one-point AG code + GS list decoder", P.n, k, &cx, cab_encode, cab_decode };

    int verbose = (trials == 1), success = 0;
    long sumE = 0; int maxE = 0;
    double t_kg = 0, t_enc = 0, t_dec = 0;

    for (long tr = 0; tr < trials; tr++) {
        gf *m = calloc((size_t)k, sizeof(gf)), *mrec = calloc((size_t)k, sizeof(gf));
        for (int j = 0; j < k; j++) m[j] = rndgf();
        if (m0a >= 0) { m[0] = (gf)m0a; if (k > 1) m[1] = (gf)m1a; }
        hqc_pk pk; hqc_sk sk; hqc_ct ct;
        gf *E = vnew(P.n), *tmp = vnew(P.n), *cw = vnew(P.n), *t = vnew(P.n), *uy = vnew(P.n);
        gf *r1dbg = vnew(P.n), *r2dbg = vnew(P.n), *edbg = vnew(P.n);

        clock_t c0 = clock();
        hqc_keygen(&P, &pk, &sk);
        clock_t c1 = clock();
        hqc_encrypt(&P, &C, &pk, m, &ct, r1dbg, r2dbg, edbg);
        clock_t c2 = clock(); /* stop timing before test-only residual reconstruction */
        /* The test harness computes the residual using the private key.
           The encryption routine itself has no access to x or y. */
        gf *aerr = vnew(P.n), *berr = vnew(P.n);
        ring_mul(P.n, aerr, sk.x, r2dbg);
        ring_mul(P.n, berr, sk.y, r1dbg);
        for (int i = 0; i < P.n; ++i) E[i] = aerr[i] ^ berr[i] ^ edbg[i];
        free(aerr); free(berr);
        int score = 0;
        int ok = hqc_decrypt(&P, &C, &sk, &ct, mrec, &score);
        clock_t c3 = clock();
        t_kg += (double)(c1 - c0) / CLOCKS_PER_SEC; t_enc += (double)(c2 - c1) / CLOCKS_PER_SEC; t_dec += (double)(c3 - c2) / CLOCKS_PER_SEC;

        int match = ok && memcmp(mrec, m, (size_t)k * sizeof(gf)) == 0;
        int wE = weightv(P.n, E);
        sumE += wE; if (wE > maxE) maxE = wE;
        success += match;

        if (verbose) {
            ring_mul(P.n, uy, ct.u, sk.y); vadd(P.n, t, ct.v, uy);
            C.encode(&C, m, cw); vadd(P.n, tmp, cw, E);
            int ident = memcmp(tmp, t, sizeof(gf) * (size_t)P.n) == 0;
            printf("========== PARAMETERS ==========\n");
            printf("seed=%u, N=%d, k=%d, wh=%d%s, wx=%d, wy=%d, wr1=%d, wr2=%d, we=%d, tbound=%d\n",
                   seed, P.n, k, P.wh, P.wh ? "" : "(dense)", P.wx, P.wy, P.wr1, P.wr2, P.we, tbound);
            printf("inner code: %s\n  basis x^i y^j (i,j,weight):", C.name);
            for (int j = 0; j < k && j < 12; j++) printf(" (%d,%d,%d)", w_j(cx.wts[j]), w_i(cx.wts[j]), cx.wts[j]);
            printf("%s\n  m=%d, GS s=%d l=%d, Delta<=%ld, guaranteed radius %d (need %d)\n\n", k > 12 ? " ..." : "", cx.m, cx.S, cx.L, cx.delta, cx.tg, tbound);
            printf("========== PLAINTEXT ==========\nm =");
            for (int j = 0; j < k && (dump_vectors || j < 8); j++) printf(" %03x", m[j]);
            printf("%s\n\n", !dump_vectors && k > 8 ? " ..." : "");
            printf("========== PUBLIC KEY ==========\n"); print_vec_brief("h", P.n, pk.h); print_vec_brief("s", P.n, pk.s);
            printf("\n========== SECRET KEY ==========\n"); print_vec_brief("x", P.n, sk.x); print_vec_brief("y", P.n, sk.y);
            printf("\n========== CIPHERTEXT (u,v) ==========\n"); print_vec_brief("u", P.n, ct.u); print_vec_brief("v", P.n, ct.v);
            if (dump_vectors) {
                printf("\n========== FULL VECTORS ==========\n");
                print_vec_full("h", P.n, pk.h); print_vec_full("s", P.n, pk.s);
                print_vec_full("x", P.n, sk.x); print_vec_full("y", P.n, sk.y);
                print_vec_full("u", P.n, ct.u); print_vec_full("v", P.n, ct.v);
                print_vec_full("E", P.n, E);
            }
            printf("\nidentity check  t = C(m) + E : %s\n", ident ? "PASS" : "FAIL");
            printf("residual weight(E) = %d / %d\n\n", wE, P.n);
            printf("========== DECRYPTION ==========\n");
            printf("original  m ="); for (int j = 0; j < k && j < 8; j++) printf(" %03x", m[j]); printf("\n");
            if (ok) {
                printf("recovered m =");
                for (int j = 0; j < k && (dump_vectors || j < 8); j++) printf(" %03x", mrec[j]);
                printf("%s  (agreement=%d/%d)\n", !dump_vectors && k > 8 ? " ..." : "", score, P.n);
            }
            else printf("recovered m = (not uniquely recovered)\n");
            printf("match: %s\n", match ? "PASS" : "FAIL");
            printf("time: keygen %.3fs  encrypt %.3fs  decrypt %.3fs\n", t_kg, t_enc, t_dec);
            if (!ident) match = 0;
        }
        free(m); free(mrec); free(E); free(tmp); free(cw); free(t); free(uy);
        free(r1dbg); free(r2dbg); free(edbg);
        hqc_free(&pk, &sk, &ct);
        if (verbose) return match ? 0 : 1;
    }
    printf("trials=%ld  success=%d  fail=%ld  (rate %.4f)\n", trials, success, trials - success, (double)success / (double)trials);
    printf("weight(E): avg %.2f  max %d  (N=%d, k=%d)\n", (double)sumE / (double)trials, maxE, P.n, k);
    printf("avg time/trial: keygen %.4fs  encrypt %.4fs  decrypt %.4fs\n", t_kg / trials, t_enc / trials, t_dec / trials);
    return success == trials ? 0 : 1;
}
