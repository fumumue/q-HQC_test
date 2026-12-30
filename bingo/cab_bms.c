/*
 * cab_bms.c -- C_ab curve y^64 + y = x^5 over GF(4096), code length n = 20224,
 *              one-point code with Berlekamp-Massey-Sakata (BMS) decoding.
 *
 *   curve   y^64 + y = x^5   over GF(2^12)      genus g = (64-1)(5-1)/2 = 126
 *           pole orders: x -> 64, y -> 5          weight of x^i y^j = 64 i + 5 j  (j < 64 for a basis)
 *           affine rational points: n = 316 * 64 = 20224  (x = 0 or x^315 = 1, 64 values of y each)
 *   code    C = { c in GF(4096)^n : sum_l c_l x_l^i y_l^j = 0  for every monomial of weight <= M }
 *           (dual one-point code C_Omega(D, M P_inf)),  redundancy = #syndromes,  d* = M - 2g + 2
 *   decode  syndromes S_ij (weight <= M)  ->  Sakata's algorithm  ->  error locator ideal
 *           (minimal polynomials)  ->  common zeros among the 20224 points  ->  error values
 *
 *   Simulation: the received word is c + e with c in C, so the syndromes equal those of the error e;
 *   a random error pattern e is generated and only its syndromes are given to the decoder.
 *
 *   BMS here runs on the whole lattice N^2 with the weight order (weight, then y-degree), the curve
 *   equation y^64 = y + x^5 extends the syndromes to y-degree >= 64, and the curve polynomial
 *   appears automatically as one of the minimal polynomials.
 *
 * build:  cc -O2 -o cab_bms cab_bms.c
 * usage:  ./cab_bms [-t ERRORS] [-m M] [-T TRIALS] [-s SEED] [-V 0|1]
 *     -t  number of symbol errors (default 100)
 *     -m  syndrome weight bound M (default 2t + 3g, which is the basic-BMS guarantee)
 *     -T  trials (default 3)         -s  seed (default 1)
 *     -V  1 = also compute the error values (default), 0 = locate only
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef uint16_t u16;
typedef uint32_t u32;
typedef uint64_t u64;

#define FIELD 4096
#define PRIM 0x1053   /* x^12 + x^6 + x^4 + x + 1 */
#define WX 64         /* pole order of x */
#define WY 5          /* pole order of y;  relation y^64 = y + x^5 */
#define GENUS ((WX - 1) * (WY - 1) / 2)

/* ---------------- GF(4096) ---------------- */
static u16 EXP[2 * FIELD], LOG[FIELD];
static int gf_init(void) {
    u32 x = 1;
    for (int i = 0; i < FIELD - 1; i++) {
        EXP[i] = (u16)x;
        if (i > 0 && x == 1) return 0;        /* not primitive */
        LOG[x] = (u16)i;
        x <<= 1;
        if (x & FIELD) x ^= PRIM;
    }
    if (x != 1) return 0;
    for (int i = FIELD - 1; i < 2 * FIELD; i++) EXP[i] = EXP[i - (FIELD - 1)];
    return 1;
}
static inline u16 gmul(u16 a, u16 b) { return (a && b) ? EXP[LOG[a] + LOG[b]] : 0; }
static inline u16 ginv(u16 a) { return EXP[(FIELD - 1) - LOG[a]]; }
static u16 gpow(u16 a, int e) { if (!a) return e == 0; return EXP[(int)(((long)LOG[a] * e) % (FIELD - 1))]; }

/* ---------------- RNG ---------------- */
static u64 rs_ = 88172645463325252ULL;
static u64 rnd(void) { rs_ ^= rs_ >> 12; rs_ ^= rs_ << 25; rs_ ^= rs_ >> 27; return rs_ * 2685821657736338717ULL; }

/* ---------------- curve points ---------------- */
static u16 *PX, *PY;
static int NP;
static void enum_points(void) {
    static u16 f64[FIELD];
    for (int y = 0; y < FIELD; y++) { u16 v = (u16)y; for (int k = 0; k < 6; k++) v = gmul(v, v); f64[y] = v; }
    PX = malloc(sizeof(u16) * 24000); PY = malloc(sizeof(u16) * 24000); NP = 0;
    for (int x = 0; x < FIELD; x++) {
        u16 x5 = gpow((u16)x, 5);
        for (int y = 0; y < FIELD; y++)
            if ((u16)(f64[y] ^ y) == x5 && NP < 24000) { PX[NP] = (u16)x; PY[NP] = (u16)y; NP++; }
    }
}

/* ---------------- lattice N^2, weight order ---------------- */
static int M, IM, JM, W;           /* W = JM + 1 (row length) */
static int *PI_, *PJ_, NPTS;       /* all lattice points of weight <= M, sorted by (weight, j) */
static u16 *S;                     /* syndrome table over the lattice */
static inline int wt(int i, int j) { return WX * i + WY * j; }
static int cmp_pts(const void *a, const void *b) {
    const int *p = a, *q = b;
    int wa = wt(p[0], p[1]), wb = wt(q[0], q[1]);
    if (wa != wb) return wa < wb ? -1 : 1;
    return p[1] < q[1] ? -1 : (p[1] > q[1]);
}
static void build_lattice(void) {
    IM = M / WX; JM = M / WY; W = JM + 1;
    int cnt = 0;
    for (int i = 0; i <= IM; i++) for (int j = 0; j <= JM; j++) if (wt(i, j) <= M) cnt++;
    int *tmp = malloc(sizeof(int) * 2 * cnt); int c = 0;
    for (int i = 0; i <= IM; i++) for (int j = 0; j <= JM; j++) if (wt(i, j) <= M) { tmp[2 * c] = i; tmp[2 * c + 1] = j; c++; }
    qsort(tmp, cnt, sizeof(int) * 2, cmp_pts);
    PI_ = malloc(sizeof(int) * cnt); PJ_ = malloc(sizeof(int) * cnt); NPTS = cnt;
    for (int k = 0; k < cnt; k++) { PI_[k] = tmp[2 * k]; PJ_[k] = tmp[2 * k + 1]; }
    free(tmp);
    S = calloc((size_t)(IM + 1) * W, sizeof(u16));
}
static void free_lattice(void) { free(PI_); free(PJ_); free(S); }

/* ---------------- polynomials (sparse) ---------------- */
typedef struct { int n; int *i, *j; u16 *c; } poly_t;
typedef struct { poly_t *f; int si, sj; } corner_t;
typedef struct { poly_t *g; int ti, tj, ei, ej; u16 d; } pool_t;

static poly_t *poly_new(int n) {
    poly_t *p = malloc(sizeof(poly_t));
    p->n = n; p->i = malloc(sizeof(int) * (n ? n : 1)); p->j = malloc(sizeof(int) * (n ? n : 1)); p->c = malloc(sizeof(u16) * (n ? n : 1));
    return p;
}
static void poly_free(poly_t *p) { if (!p) return; free(p->i); free(p->j); free(p->c); free(p); }

static u16 *ACC; static unsigned char *MARK; static int *TOUCH, NTOUCH;
static void add_terms(const poly_t *f, int di, int dj, u16 coef) {
    for (int t = 0; t < f->n; t++) {
        int idx = (f->i[t] + di) * W + (f->j[t] + dj);
        if (!MARK[idx]) { MARK[idx] = 1; TOUCH[NTOUCH++] = idx; }
        ACC[idx] ^= gmul(f->c[t], coef);
    }
}
/* result = ca * x^(ai,aj) fa + cb * x^(bi,bj) fb (fb may be NULL); divided by the coefficient at (si,sj) if norm */
static poly_t *build(const poly_t *fa, int ai, int aj, u16 ca, const poly_t *fb, int bi, int bj, u16 cb, int si, int sj) {
    NTOUCH = 0;
    add_terms(fa, ai, aj, ca);
    if (fb) add_terms(fb, bi, bj, cb);
    u16 lead = ACC[si * W + sj];
    int cnt = 0;
    for (int k = 0; k < NTOUCH; k++) if (ACC[TOUCH[k]]) cnt++;
    poly_t *p = poly_new(cnt);
    u16 sc = lead ? ginv(lead) : 1;
    int q = 0;
    for (int k = 0; k < NTOUCH; k++) {
        int idx = TOUCH[k];
        if (ACC[idx]) { p->i[q] = idx / W; p->j[q] = idx % W; p->c[q] = (lead && lead != 1) ? gmul(ACC[idx], sc) : ACC[idx]; q++; }
        ACC[idx] = 0; MARK[idx] = 0;
    }
    return p;
}
static u16 dis(const poly_t *f, int si, int sj, int ni, int nj) {
    int di = ni - si, dj = nj - sj; u16 acc = 0;
    for (int t = 0; t < f->n; t++) acc ^= gmul(f->c[t], S[(f->i[t] + di) * W + f->j[t] + dj]);
    return acc;
}

/* ---------------- Sakata's algorithm ---------------- */
typedef struct { int si, sj, type, a, b; } gen_t;     /* type: 0 keep corner a, 1 shifted failing a, 2 failing a + pool b, 3 failing a + failing b */
static int cmp_gen(const void *x, const void *y) {
    const gen_t *p = x, *q = y;
    if (p->si != q->si) return p->si < q->si ? -1 : 1;
    if (p->sj != q->sj) return p->sj < q->sj ? -1 : 1;
    return p->type - q->type;
}
static inline int imax(int a, int b) { return a > b ? a : b; }

static corner_t *CS; static int NC;     /* corners = minimal polynomials */
static pool_t *POOL; static int NPOOL;

static void pool_add(poly_t *g, int ti, int tj, int ei, int ej, u16 d) {
    int ki = ti - ei, kj = tj - ej;
    for (int p = 0; p < NPOOL; p++)
        if (POOL[p].ti - POOL[p].ei <= ki && POOL[p].tj - POOL[p].ej <= kj) { poly_free(g); return; }
    int w = 0;
    for (int p = 0; p < NPOOL; p++) {
        if (ki <= POOL[p].ti - POOL[p].ei && kj <= POOL[p].tj - POOL[p].ej) poly_free(POOL[p].g);
        else POOL[w++] = POOL[p];
    }
    NPOOL = w;
    POOL[NPOOL].g = g; POOL[NPOOL].ti = ti; POOL[NPOOL].tj = tj; POOL[NPOOL].ei = ei; POOL[NPOOL].ej = ej; POOL[NPOOL].d = d;
    NPOOL++;
}

static void bms_run(void) {
    NC = 1; CS = malloc(sizeof(corner_t) * 8192); NPOOL = 0; POOL = malloc(sizeof(pool_t) * 8192);
    poly_t *one = poly_new(1); one->i[0] = 0; one->j[0] = 0; one->c[0] = 1;
    CS[0].f = one; CS[0].si = 0; CS[0].sj = 0;
    u16 *d = malloc(sizeof(u16) * 8192);
    int *fail = malloc(sizeof(int) * 8192);
    int ngmax = 1 << 20;
    gen_t *gens = malloc(sizeof(gen_t) * ngmax);
    corner_t *NCS = malloc(sizeof(corner_t) * 8192);
    unsigned char *kept = malloc(8192);

    for (int pt = 0; pt < NPTS; pt++) {
        int ni = PI_[pt], nj = PJ_[pt];
        int nf = 0;
        for (int k = 0; k < NC; k++) {
            d[k] = 0;
            if (CS[k].si <= ni && CS[k].sj <= nj) {
                d[k] = dis(CS[k].f, CS[k].si, CS[k].sj, ni, nj);
                if (d[k]) fail[nf++] = k;
            }
        }
        if (!nf) continue;
        int ng = 0;
        for (int k = 0; k < NC; k++) {
            if (d[k]) continue;
            gens[ng].si = CS[k].si; gens[ng].sj = CS[k].sj; gens[ng].type = 0; gens[ng].a = k; gens[ng].b = -1; ng++;
        }
        for (int q = 0; q < nf; q++) {
            int a = fail[q];
            gens[ng].si = ni + 1; gens[ng].sj = CS[a].sj; gens[ng].type = 1; gens[ng].a = a; gens[ng].b = 0; ng++;
            gens[ng].si = CS[a].si; gens[ng].sj = nj + 1; gens[ng].type = 1; gens[ng].a = a; gens[ng].b = 1; ng++;
            for (int p = 0; p < NPOOL; p++) {
                int si = imax(CS[a].si, ni - POOL[p].ei + POOL[p].ti);
                int sj = imax(CS[a].sj, nj - POOL[p].ej + POOL[p].tj);
                if (si > ni || sj > nj) continue;
                if (ng < ngmax) { gens[ng].si = si; gens[ng].sj = sj; gens[ng].type = 2; gens[ng].a = a; gens[ng].b = p; ng++; }
            }
            for (int q2 = q + 1; q2 < nf; q2++) {
                int a2 = fail[q2];
                if (d[a] == d[a2]) continue;
                if (ng < ngmax) { gens[ng].si = imax(CS[a].si, CS[a2].si); gens[ng].sj = imax(CS[a].sj, CS[a2].sj); gens[ng].type = 3; gens[ng].a = a; gens[ng].b = a2; ng++; }
            }
        }
        /* drop generators that can never be applied (weight > M) */
        int w = 0;
        for (int g = 0; g < ng; g++) if (wt(gens[g].si, gens[g].sj) <= M) gens[w++] = gens[g];
        ng = w;
        qsort(gens, ng, sizeof(gen_t), cmp_gen);
        /* minimal elements */
        int nn = 0, minsj = 1 << 30;
        memset(kept, 0, NC);
        for (int g = 0; g < ng; g++) {
            if (gens[g].sj >= minsj) continue;
            minsj = gens[g].sj;
            gen_t *G = &gens[g];
            corner_t *out = &NCS[nn++];
            out->si = G->si; out->sj = G->sj;
            if (G->type == 0) { out->f = CS[G->a].f; kept[G->a] = 1; }
            else if (G->type == 1) {
                int di = G->si - CS[G->a].si, dj = G->sj - CS[G->a].sj;
                out->f = build(CS[G->a].f, di, dj, 1, NULL, 0, 0, 0, G->si, G->sj);
            } else if (G->type == 2) {
                pool_t *B = &POOL[G->b];
                int ai = G->si - CS[G->a].si, aj = G->sj - CS[G->a].sj;
                int bi = G->si - (ni - B->ei) - B->ti, bj = G->sj - (nj - B->ej) - B->tj;
                u16 coef = gmul(d[G->a], ginv(B->d));
                out->f = build(CS[G->a].f, ai, aj, 1, B->g, bi, bj, coef, G->si, G->sj);
            } else {
                int a1 = G->a, a2 = G->b;
                u16 coef = gmul(d[a1], ginv(d[a2]));
                out->f = build(CS[a1].f, G->si - CS[a1].si, G->sj - CS[a1].sj, 1, CS[a2].f, G->si - CS[a2].si, G->sj - CS[a2].sj, coef, G->si, G->sj);
            }
        }
        /* failing corners go to the pool (or are freed); other dropped corners are freed */
        for (int k = 0; k < NC; k++) {
            if (kept[k]) continue;
            if (d[k]) pool_add(CS[k].f, CS[k].si, CS[k].sj, ni, nj, d[k]);
            else poly_free(CS[k].f);
        }
        NC = nn;
        memcpy(CS, NCS, sizeof(corner_t) * nn);
    }
    free(d); free(fail); free(gens); free(NCS); free(kept);
    for (int p = 0; p < NPOOL; p++) poly_free(POOL[p].g);
    free(POOL);
}

/* ---------------- error locating and values ---------------- */
static int DELTA_N, *DI, *DJ;
static int compute_delta(void) {       /* returns 0 if the staircase is not bounded */
    int *bound = malloc(sizeof(int) * (JM + 2));
    for (int j = 0; j <= JM; j++) {
        int b = 1 << 30;
        for (int k = 0; k < NC; k++) if (CS[k].sj <= j && CS[k].si < b) b = CS[k].si;
        bound[j] = b;
    }
    long cnt = 0;
    for (int j = 0; j <= JM; j++) { if (bound[j] >= (1 << 29)) { free(bound); return 0; } cnt += bound[j]; }
    DELTA_N = (int)cnt; DI = malloc(sizeof(int) * (cnt ? cnt : 1)); DJ = malloc(sizeof(int) * (cnt ? cnt : 1));
    int q = 0;
    for (int j = 0; j <= JM; j++) for (int i = 0; i < bound[j]; i++) { DI[q] = i; DJ[q] = j; q++; }
    free(bound);
    return 1;
}
static u16 *XP, *YP;
static void powers(int l, int imax_, int jmax_) {
    XP[0] = 1; for (int i = 1; i <= imax_; i++) XP[i] = gmul(XP[i - 1], PX[l]);
    YP[0] = 1; for (int j = 1; j <= jmax_; j++) YP[j] = gmul(YP[j - 1], PY[l]);
}
static u16 eval_poly(const poly_t *f, int l) {
    int mi = 0, mj = 0;
    for (int t = 0; t < f->n; t++) { if (f->i[t] > mi) mi = f->i[t]; if (f->j[t] > mj) mj = f->j[t]; }
    powers(l, mi, mj);
    u16 acc = 0;
    for (int t = 0; t < f->n; t++) acc ^= gmul(f->c[t], gmul(XP[f->i[t]], YP[f->j[t]]));
    return acc;
}
static int locate(int *found, int maxfound) {
    int best = 0;
    for (int k = 1; k < NC; k++) if (CS[k].f->n < CS[best].f->n) best = k;
    int *cand = malloc(sizeof(int) * NP), nc = 0;
    for (int l = 0; l < NP; l++) if (eval_poly(CS[best].f, l) == 0) cand[nc++] = l;
    for (int k = 0; k < NC && nc; k++) {
        if (k == best) continue;
        int w = 0;
        for (int q = 0; q < nc; q++) if (eval_poly(CS[k].f, cand[q]) == 0) cand[w++] = cand[q];
        nc = w;
    }
    int r = nc < maxfound ? nc : maxfound;
    memcpy(found, cand, sizeof(int) * r);
    free(cand);
    return nc;
}
static int solve_values(const int *pos, int t, u16 *vals) {
    u16 *A = malloc(sizeof(u16) * (size_t)t * t), *b = malloc(sizeof(u16) * t);
    for (int c = 0; c < t; c++) {
        powers(pos[c], IM, JM);
        for (int r = 0; r < t; r++) A[(size_t)r * t + c] = gmul(XP[DI[r]], YP[DJ[r]]);
    }
    for (int r = 0; r < t; r++) b[r] = S[DI[r] * W + DJ[r]];
    int *lg = malloc(sizeof(int) * t);
    for (int c = 0; c < t; c++) {
        int pr = -1;
        for (int r = c; r < t; r++) if (A[(size_t)r * t + c]) { pr = r; break; }
        if (pr < 0) { free(A); free(b); free(lg); return 0; }
        if (pr != c) {
            for (int k = c; k < t; k++) { u16 tmp = A[(size_t)pr * t + k]; A[(size_t)pr * t + k] = A[(size_t)c * t + k]; A[(size_t)c * t + k] = tmp; }
            u16 tmp = b[pr]; b[pr] = b[c]; b[c] = tmp;
        }
        u16 iv = ginv(A[(size_t)c * t + c]);
        for (int k = c; k < t; k++) A[(size_t)c * t + k] = gmul(A[(size_t)c * t + k], iv);
        b[c] = gmul(b[c], iv);
        for (int k = c; k < t; k++) lg[k] = A[(size_t)c * t + k] ? LOG[A[(size_t)c * t + k]] : -1;
        for (int r = c + 1; r < t; r++) {
            u16 f = A[(size_t)r * t + c];
            if (!f) continue;
            int lf = LOG[f];
            for (int k = c; k < t; k++) if (lg[k] >= 0) A[(size_t)r * t + k] ^= EXP[lf + lg[k]];
            if (b[c]) b[r] ^= EXP[lf + LOG[b[c]]];
        }
    }
    for (int c = t - 1; c >= 0; c--) {
        u16 acc = b[c];
        for (int k = c + 1; k < t; k++) acc ^= gmul(A[(size_t)c * t + k], vals[k]);
        vals[c] = acc;
    }
    free(A); free(b); free(lg);
    return 1;
}

/* ---------------- main ---------------- */
static int cmp_int(const void *a, const void *b) { int x = *(const int *)a, y = *(const int *)b; return (x > y) - (x < y); }

int main(int argc, char **argv) {
    int t = 5000, mset = -1, T = 3, doval = 1; u64 seed = 1;
    for (int i = 1; i + 1 < argc; i += 2) {
        const char *o = argv[i]; long v = atol(argv[i + 1]);
        if (!strcmp(o, "-t")) t = (int)v; else if (!strcmp(o, "-m")) mset = (int)v;
        else if (!strcmp(o, "-T")) T = (int)v; else if (!strcmp(o, "-s")) seed = (u64)v; else if (!strcmp(o, "-V")) doval = (int)v;
        else { fprintf(stderr, "unknown option %s\n", o); return 1; }
    }
    if (!gf_init()) { fprintf(stderr, "GF(4096) polynomial is not primitive\n"); return 1; }
    rs_ ^= seed * 0x9E3779B97F4A7C15ULL; for (int i = 0; i < 8; i++) rnd();
    enum_points();
    int g = GENUS;
    M = mset >= 0 ? mset : 2 * t + 3 * g;
    printf("curve y^64+y=x^5 over GF(4096): genus %d, %d affine points (expected 316*64 = 20224)\n", g, NP);
    build_lattice();
    int nsyn = 0;
    for (int k = 0; k < NPTS; k++) if (PJ_[k] < WX) nsyn++;
    int dstar = M - 2 * g + 2;
    printf("M=%d: %d syndromes (redundancy), k = n - %d = %d, designed distance d* = %d\n", M, nsyn, nsyn, NP - nsyn, dstar);
    printf("capacity: basic BMS guaranteed t <= %d,  majority-voting bound t <= %d;  trying t = %d\n", (dstar - 1 - g) / 2, (dstar - 1) / 2, t);
    ACC = calloc((size_t)(IM + 1) * W, sizeof(u16)); MARK = calloc((size_t)(IM + 1) * W, 1); TOUCH = malloc(sizeof(int) * (size_t)(IM + 1) * W);
    XP = malloc(sizeof(u16) * (IM + 2)); YP = malloc(sizeof(u16) * (JM + 2));
    int okc = 0;
    for (int tr = 0; tr < T; tr++) {
        /* random error of weight t */
        int *pos = malloc(sizeof(int) * t); u16 *val = malloc(sizeof(u16) * t);
        char *used = calloc(NP, 1);
        for (int q = 0; q < t; q++) { int p; do p = (int)(rnd() % NP); while (used[p]); used[p] = 1; pos[q] = p; val[q] = (u16)(1 + rnd() % (FIELD - 1)); }
        free(used);
        clock_t c0 = clock();
        memset(S, 0, sizeof(u16) * (size_t)(IM + 1) * W);
        for (int q = 0; q < t; q++) {                       /* base syndromes j < 64 */
            u16 xi = val[q];
            for (int i = 0; i <= IM; i++) {
                u16 acc = xi;
                for (int j = 0; j < WX && wt(i, j) <= M; j++) { S[i * W + j] ^= acc; acc = gmul(acc, PY[pos[q]]); }
                xi = gmul(xi, PX[pos[q]]);
            }
        }
        for (int k = 0; k < NPTS; k++) {                    /* extension by y^64 = y + x^5 */
            int i = PI_[k], j = PJ_[k];
            if (j >= WX) S[i * W + j] = S[i * W + j - 63] ^ S[(i + 5) * W + j - 64];
        }
        double t_syn = (double)(clock() - c0) / CLOCKS_PER_SEC;
        c0 = clock();
        bms_run();
        double t_bms = (double)(clock() - c0) / CLOCKS_PER_SEC;
        int bounded = compute_delta();
        printf("trial %d: syndromes %.2fs, BMS %.2fs: %d minimal polynomials, ", tr, t_syn, t_bms, NC);
        int success = 0;
        if (!bounded) printf("staircase not bounded (not enough syndromes / too many errors)\n");
        else {
            printf("|Delta| = %d (number of errors found = %d)\n", DELTA_N, DELTA_N);
            int *found = malloc(sizeof(int) * (NP > 0 ? NP : 1));
            c0 = clock();
            int nfound = locate(found, NP);
            double t_loc = (double)(clock() - c0) / CLOCKS_PER_SEC;
            printf("         common zeros on the curve: %d (%.2fs)", nfound, t_loc);
            if (nfound != DELTA_N) printf("  -> decoding failure (zero set size differs from |Delta|)\n");
            else {
                qsort(found, nfound, sizeof(int), cmp_int);
                int *truth = malloc(sizeof(int) * t); memcpy(truth, pos, sizeof(int) * t); qsort(truth, t, sizeof(int), cmp_int);
                int same = (nfound == t);
                for (int q = 0; q < nfound && same; q++) if (found[q] != truth[q]) same = 0;
                printf("  positions %s", same ? "match the truth" : "DIFFER from the truth");
                if (doval && nfound > 0) {
                    u16 *vv = malloc(sizeof(u16) * nfound);
                    c0 = clock();
                    int ok = solve_values(found, nfound, vv);
                    double t_val = (double)(clock() - c0) / CLOCKS_PER_SEC;
                    int vsame = ok && same;
                    if (vsame) for (int q = 0; q < nfound; q++) { int w2 = -1; for (int r = 0; r < t; r++) if (pos[r] == found[q]) { w2 = r; break; } if (w2 < 0 || val[w2] != vv[q]) { vsame = 0; break; } }
                    printf(", values %s (%.2fs)", ok ? (vsame ? "match" : "differ") : "unsolvable", t_val);
                    success = vsame;
                    free(vv);
                } else success = same;
                printf("\n");
                free(truth);
            }
            free(found);
            free(DI); free(DJ);
        }
        printf("         => %s\n", success ? "SUCCESS" : "FAIL");
        okc += success;
        for (int k = 0; k < NC; k++) poly_free(CS[k].f);
        free(CS);
        free(pos); free(val);
    }
    printf("successes %d / %d  (t=%d errors, n=%d, M=%d)\n", okc, T, t, NP, M);
    return 0;
}
