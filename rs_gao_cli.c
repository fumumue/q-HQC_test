/* Gao decoder for evaluation RS codes over GF(2^m).
 * Build: cc -O3 -march=native -std=c11 -Wall -Wextra rs_gao_cli.c -o rs_gao
 * Run:   ./rs_gao --m 15 --poly 0x8003 --len 20000 --k 1000 --errors 5000 --seed 1
 *
 * --poly is the full primitive polynomial including its x^m term.
 * Evaluation points are the field elements 0,1,...,n-1 (integer polynomial basis).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <errno.h>
#include <limits.h>

#define MAX_M 15
#define MAX_Q (1u << MAX_M)
#define MAX_ORDER (MAX_Q - 1u)
static uint16_t expt[2u * MAX_ORDER];
static uint16_t logt[MAX_Q];
static uint32_t state = 1;
static unsigned field_m, field_q, field_order, field_mask;
static uint32_t field_poly;

static uint32_t rnd32(void) {
    uint32_t x = state;
    x ^= x << 13; x ^= x >> 17; x ^= x << 5;
    return state = x;
}

/* Returns 0 only if x is primitive for the supplied polynomial. */
static int field_init(unsigned m, uint32_t poly) {
    field_m = m;
    field_q = 1u << m;
    field_order = field_q - 1u;
    field_mask = field_q - 1u;
    field_poly = poly;
    memset(logt, 0xff, sizeof(logt));
    uint32_t x = 1;
    for (unsigned i = 0; i < field_order; ++i) {
        if (x == 0 || x >= field_q || logt[x] != UINT16_MAX) return -1;
        expt[i] = (uint16_t)x;
        logt[x] = (uint16_t)i;
        x <<= 1;
        if (x & field_q) x ^= poly;
        x &= field_mask;
    }
    if (x != 1) return -1;
    for (unsigned i = field_order; i < 2u * field_order; ++i)
        expt[i] = expt[i - field_order];
    return 0;
}

static inline uint16_t gm(uint16_t a, uint16_t b) {
    if (!a || !b) return 0;
    return expt[(unsigned)logt[a] + (unsigned)logt[b]];
}
static inline uint16_t gi(uint16_t a) {
    return a ? expt[field_order - (unsigned)logt[a]] : 0;
}
static inline uint16_t gd(uint16_t a, uint16_t b) {
    return a ? gm(a, gi(b)) : 0;
}

typedef struct { int d; uint16_t *c; } Poly;
static Poly allocp(int d) {
    Poly p = {d, calloc((size_t)d + 1u, sizeof(uint16_t))};
    return p;
}
static void trim(Poly *p) {
    while (p->d > 0 && !p->c[p->d]) --p->d;
}
static void frep(Poly *p) { free(p->c); p->c = NULL; p->d = 0; }

static Poly mul_linear(const Poly *a, uint16_t root) {
    Poly b = allocp(a->d + 1);
    if (!b.c) return (Poly){0, NULL};
    for (int i = 0; i <= a->d; ++i) {
        b.c[i] ^= gm(a->c[i], root);
        b.c[i + 1] ^= a->c[i];
    }
    trim(&b);
    return b;
}

static Poly interpolate(int n, const uint16_t *x, const uint16_t *y) {
    uint16_t *dd = malloc((size_t)n * sizeof(uint16_t));
    if (!dd) return (Poly){0, NULL};
    memcpy(dd, y, (size_t)n * sizeof(uint16_t));
    for (int order = 1; order < n; ++order)
        for (int j = n - 1; j >= order; --j)
            dd[j] = gd((uint16_t)(dd[j] ^ dd[j - 1]),
                       (uint16_t)(x[j] ^ x[j - order]));

    Poly r = allocp(n - 1), basis = allocp(0);
    if (!r.c || !basis.c) {
        free(dd); frep(&r); frep(&basis); return (Poly){0, NULL};
    }
    r.c[0] = dd[0]; basis.c[0] = 1;
    for (int i = 1; i < n; ++i) {
        Poly nb = mul_linear(&basis, x[i - 1]);
        if (!nb.c) { free(dd); frep(&r); frep(&basis); return (Poly){0, NULL}; }
        frep(&basis); basis = nb;
        if (dd[i])
            for (int j = 0; j <= basis.d; ++j)
                r.c[j] ^= gm(dd[i], basis.c[j]);
    }
    trim(&r); frep(&basis); free(dd);
    return r;
}

static Poly product_points(int n, const uint16_t *x) {
    Poly g = allocp(0);
    if (!g.c) return (Poly){0, NULL};
    g.c[0] = 1;
    for (int i = 0; i < n; ++i) {
        Poly h = mul_linear(&g, x[i]);
        if (!h.c) { frep(&g); return (Poly){0, NULL}; }
        frep(&g); g = h;
    }
    return g;
}

/* Polynomial remainder; if quot != NULL, also returns the quotient. */
static Poly rem_poly(const Poly *a, const Poly *b, Poly *quot) {
    if (!b->c || (b->d == 0 && !b->c[0])) return (Poly){0, NULL};
    Poly r = allocp(a->d);
    Poly q = allocp(a->d >= b->d ? a->d - b->d : 0);
    if (!r.c || !q.c) { frep(&r); frep(&q); return (Poly){0, NULL}; }
    memcpy(r.c, a->c, ((size_t)a->d + 1u) * sizeof(uint16_t));
    trim(&r);
    uint16_t inv = gi(b->c[b->d]);
    while (r.d >= b->d && !(r.d == 0 && !r.c[0])) {
        int sh = r.d - b->d;
        uint16_t z = gm(r.c[r.d], inv);
        q.c[sh] ^= z;
        for (int j = 0; j <= b->d; ++j)
            r.c[j + sh] ^= gm(z, b->c[j]);
        trim(&r);
    }
    trim(&q);
    if (quot) *quot = q; else frep(&q);
    return r;
}

static Poly addmul(const Poly *a, const Poly *q, const Poly *b) {
    int zd = a->d;
    if (q->d + b->d > zd) zd = q->d + b->d;
    Poly z = allocp(zd);
    if (!z.c) return (Poly){0, NULL};
    memcpy(z.c, a->c, ((size_t)a->d + 1u) * sizeof(uint16_t));
    for (int i = 0; i <= q->d; ++i) if (q->c[i])
        for (int j = 0; j <= b->d; ++j)
            z.c[i + j] ^= gm(q->c[i], b->c[j]);
    trim(&z);
    return z;
}

static int divide_exact(const Poly *a, const Poly *b, Poly *out) {
    Poly q = {0, NULL};
    Poly r = rem_poly(a, b, &q);
    if (!r.c) { frep(&q); return 0; }
    int ok = (r.d == 0 && r.c[0] == 0);
    frep(&r);
    if (!ok) { frep(&q); return 0; }
    *out = q;
    return 1;
}

static uint16_t eval(const Poly *p, uint16_t x) {
    uint16_t z = 0;
    for (int i = p->d; i >= 0; --i) z = gm(z, x) ^ p->c[i];
    return z;
}

static void usage(const char *prog) {
    printf("Usage: %s [options]\n"
           "  --m M          field GF(2^M), 2 <= M <= 15 (default 15)\n"
           "  --poly P       primitive polynomial, full form incl. x^M (auto for m=6,8,12,15)\n"
           "  --len N        RS code length, 2 <= N <= 2^M (default 20000)\n"
           "  --k K          message dimension, 1 <= K < N (default 1000)\n"
           "  --errors E     number of symbol errors (default 5000)\n"
           "  --seed S       random seed (default 1)\n"
           "  --help         show this help\n\n"
           "Example: %s --m 15 --poly 0x8003 --len 20000 --k 1000 --errors 5000 --seed 1\n"
           "Note: Gao decoding is unique decoding; E must be <= floor((N-K)/2).\n",
           prog, prog);
}

static int parse_u32(const char *s, uint32_t *out) {
    char *end = NULL;
    errno = 0;
    unsigned long v = strtoul(s, &end, 0);
    if (errno || !s[0] || !end || *end || v > UINT32_MAX) return -1;
    *out = (uint32_t)v;
    return 0;
}

int main(int argc, char **argv) {
    unsigned m = 15;
    uint32_t poly = 0, seed = 1, tmp;
    int poly_set = 0;
    int n = 20000, k = 1000, errors = 5000;
    for (int i = 1; i < argc; ++i) {
        if (!strcmp(argv[i], "--help") || !strcmp(argv[i], "-h")) {
            usage(argv[0]); return 0;
        } else if (!strcmp(argv[i], "--m") || !strcmp(argv[i], "--poly") ||
                   !strcmp(argv[i], "--len") || !strcmp(argv[i], "--k") ||
                   !strcmp(argv[i], "--errors") || !strcmp(argv[i], "--seed")) {
            const char *opt = argv[i];
            if (++i >= argc) { fprintf(stderr, "missing value for %s\n", opt); return 2; }
            if (parse_u32(argv[i], &tmp)) { fprintf(stderr, "invalid value for %s: %s\n", opt, argv[i]); return 2; }
            if (!strcmp(opt, "--m")) m = tmp;
            else if (!strcmp(opt, "--poly")) { poly = tmp; poly_set = 1; }
            else if (!strcmp(opt, "--len")) { if (tmp > INT_MAX) return 2; n = (int)tmp; }
            else if (!strcmp(opt, "--k")) { if (tmp > INT_MAX) return 2; k = (int)tmp; }
            else if (!strcmp(opt, "--errors")) { if (tmp > INT_MAX) return 2; errors = (int)tmp; }
            else seed = tmp;
        } else {
            fprintf(stderr, "unknown option: %s\n", argv[i]); usage(argv[0]); return 2;
        }
    }
    if (!poly_set) {
        switch (m) {
            case 6: poly = 0x43u; break;
            case 8: poly = 0x11du; break;
            case 12: poly = 0x1053u; break;
            case 15: poly = 0x8003u; break;
            default:
                fprintf(stderr, "--poly is required for m=%u (automatic defaults: m=6,8,12,15)\n", m);
                return 2;
        }
    }
    if (m < 2 || m > MAX_M || poly >= (1u << (m + 1u)) ||
        !(poly & (1u << m)) || !(poly & 1u)) {
        fprintf(stderr, "invalid field parameters: require 2<=m<=%d and a degree-m polynomial with constant term 1\n", MAX_M);
        return 2;
    }
    if (n < 2 || (unsigned)n > (1u << m) || k < 1 || k >= n || errors < 0 ||
        errors > (n - k) / 2) {
        fprintf(stderr, "invalid RS parameters: require 2<=len<=2^m, 1<=k<len, 0<=errors<=floor((len-k)/2)\n");
        fprintf(stderr, "current: m=%u len=%d k=%d errors=%d; radius=%d\n", m, n, k, errors, (n-k)/2);
        return 2;
    }
    if (field_init(m, poly)) {
        fprintf(stderr, "field polynomial 0x%x is not primitive for GF(2^%u)\n", poly, m);
        return 2;
    }
    state = seed ? seed : 1;

    uint16_t *x = malloc((size_t)n * sizeof(uint16_t));
    uint16_t *y = malloc((size_t)n * sizeof(uint16_t));
    uint16_t *f = malloc((size_t)k * sizeof(uint16_t));
    unsigned char *used = calloc((size_t)n, 1);
    if (!x || !y || !f || !used) {
        fprintf(stderr, "allocation failed\n"); free(x); free(y); free(f); free(used); return 1;
    }
    for (int i = 0; i < n; ++i) x[i] = (uint16_t)i;
    for (int j = 0; j < k; ++j) f[j] = (uint16_t)(rnd32() & field_mask);
    for (int i = 0; i < n; ++i) {
        uint16_t z = 0;
        for (int j = k - 1; j >= 0; --j) z = gm(z, x[i]) ^ f[j];
        y[i] = z;
    }
    for (int e = 0; e < errors; ++e) {
        int p;
        do { p = (int)(rnd32() % (uint32_t)n); } while (used[p]);
        used[p] = 1;
        uint16_t z;
        do { z = (uint16_t)(rnd32() & field_mask); } while (z == y[p]);
        y[p] = z;
    }

    printf("Gao RS decoder: GF(2^%u), poly=0x%x, n=%d, k=%d, symbol_errors=%d, unique_radius=%d, seed=%u\n",
           m, poly, n, k, errors, (n-k)/2, seed);
    fflush(stdout);
    clock_t t0 = clock();
    Poly R = interpolate(n, x, y), G = product_points(n, x);
    if (!R.c || !G.c) {
        fprintf(stderr, "allocation failed during interpolation\n");
        if (R.c) frep(&R);
        if (G.c) frep(&G);
        free(x); free(y); free(f); free(used); return 1;
    }
    printf("interpolation + G(X): %.3f s (deg R=%d, deg G=%d)\n",
           (double)(clock()-t0)/CLOCKS_PER_SEC, R.d, G.d);
    fflush(stdout);

    Poly r0 = G, r1 = R, t0p = allocp(0), t1p = allocp(0);
    G.c = NULL; R.c = NULL;
    if (!t0p.c || !t1p.c) {
        fprintf(stderr, "allocation failed during Euclidean setup\n");
        frep(&r0); frep(&r1); frep(&t0p); frep(&t1p);
        free(x); free(y); free(f); free(used); return 1;
    }
    t1p.c[0] = 1;
    int bound = (n + k - 1) / 2;
    t0 = clock();
    while (r1.d > bound && !(r1.d == 0 && r1.c[0] == 0)) {
        Poly q = {0, NULL};
        Poly r2 = rem_poly(&r0, &r1, &q);
        if (!r2.c || !q.c) {
            fprintf(stderr, "allocation/division failure in Euclidean algorithm\n");
            frep(&q); if (r2.c) frep(&r2); break;
        }
        Poly t2 = addmul(&t0p, &q, &t1p);
        frep(&r0); r0 = r1; r1 = r2;
        frep(&t0p); t0p = t1p; t1p = t2;
        frep(&q);
        if (!t1p.c) { fprintf(stderr, "allocation failure in Euclidean update\n"); break; }
    }
    printf("Euclidean decoding: %.3f s (deg remainder=%d, deg locator=%d)\n",
           (double)(clock()-t0)/CLOCKS_PER_SEC, r1.d, t1p.d);
    fflush(stdout);

    Poly msg = {0, NULL};
    int ok = t1p.c && t1p.d <= (n-k)/2 && divide_exact(&r1, &t1p, &msg) && msg.d < k;
    int agree = 0;
    if (ok) for (int i = 0; i < n; ++i) if (eval(&msg, x[i]) == y[i]) ++agree;
    printf("decode=%s, agreement=%d/%d, required=%d\n",
           ok && agree >= n-errors ? "SUCCESS" : "FAIL", agree, n, n-errors);
    printf("original message:");
    for (int i = 0; i < k; ++i) printf(" %04x", f[i]);
    putchar('\n');
    if (ok) {
        printf("recovered message:");
        for (int i = 0; i < k; ++i) printf(" %04x", i <= msg.d ? msg.c[i] : 0);
        putchar('\n');
        printf("message_equal=%s\n", msg.d < k && memcmp(f, msg.c, (size_t)k*sizeof(uint16_t)) == 0 ? "YES" : "NO");
    }
    frep(&r0); frep(&r1); frep(&t0p); frep(&t1p); if (msg.c) frep(&msg);
    free(x); free(y); free(f); free(used);
    return ok && agree >= n-errors ? 0 : 3;
}
