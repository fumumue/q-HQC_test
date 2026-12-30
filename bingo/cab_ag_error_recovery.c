/*
 * cab_ag_error_recovery.c
 *
 * Genuine one-point AG evaluation code on C: y^64 + y = x^5 over GF(2^12).
 * For G = 5 Q_inf, L(G) = span{1,y}; hence c(P)=a+b*y(P).
 *
 * This is a randomized two-point consensus decoder for this PARTICULAR
 * 2-dimensional AG code. It is not a Kötter/Guruswami-Sudan decoder.
 * It recovers the complete error vector E = received - decoded_codeword.
 *
 * Build:
 *   cc -O2 -std=c11 -Wall -Wextra cab_ag_error_recovery.c -o cab_ag_error_recovery
 *
 * Run:
 *   ./cab_ag_error_recovery [seed] [N] [error_weight] [trials]
 *
 * Example:
 *   ./cab_ag_error_recovery 1 20000 9000 500
 *
 * Output:
 *   recovered_error.txt : all N error symbols, one per coordinate
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define Q 4096
#define MASK 0x0fff
#define RED 0x1053
#define MAX_POINTS 20300

typedef uint16_t gf;
static gf px[MAX_POINTS], py[MAX_POINTS];
static int npoints;

static uint32_t rng_state = 1;
static uint32_t rnd32(void) {
    rng_state ^= rng_state << 13;
    rng_state ^= rng_state >> 17;
    rng_state ^= rng_state << 5;
    return rng_state;
}
static gf rndgf_nonzero(void) { return (gf)(1 + rnd32() % (Q - 1)); }

static gf gf_mul(gf a, gf b) {
    uint32_t aa = a, bb = b, r = 0;
    for (int i = 0; i < 12; ++i) {
        if (bb & 1u) r ^= aa;
        bb >>= 1;
        aa <<= 1;
        if (aa & 0x1000u) aa ^= RED;
    }
    return (gf)(r & MASK);
}
static gf gf_pow(gf a, unsigned e) {
    gf r = 1;
    while (e) {
        if (e & 1u) r = gf_mul(r, a);
        a = gf_mul(a, a);
        e >>= 1;
    }
    return r;
}
static gf gf_inv(gf a) { return a ? gf_pow(a, 4094) : 0; }
static gf gf_div(gf a, gf b) { return gf_mul(a, gf_inv(b)); }

/* Enumerate every affine rational point by scanning x,y in GF(4096). */
static void enumerate_points(void) {
    gf lmap[Q];
    for (int y = 0; y < Q; ++y)
        lmap[y] = gf_pow((gf)y, 64) ^ (gf)y;

    npoints = 0;
    for (int x = 0; x < Q; ++x) {
        gf rhs = gf_pow((gf)x, 5);
        for (int y = 0; y < Q; ++y) {
            if (lmap[y] == rhs) {
                if (npoints >= MAX_POINTS) {
                    fprintf(stderr, "point buffer overflow\n");
                    exit(2);
                }
                px[npoints] = (gf)x;
                py[npoints] = (gf)y;
                ++npoints;
            }
        }
    }
}

/* Codeword c_i = a + b*y(P_i), with addition in characteristic 2. */
static void encode(gf *c, const gf *y, int n, gf a, gf b) {
    for (int i = 0; i < n; ++i)
        c[i] = a ^ gf_mul(b, y[i]);
}

/*
 * Randomized consensus decoder:
 * choose two positions with different y-values, interpolate a,b,
 * and count agreements over all n coordinates.
 *
 * It is tailored to L(5 Q_inf)=<1,y>. Success is probabilistic,
 * not a worst-case decoding guarantee.
 */
static int decode_consensus(const gf *r, const gf *y, int n, int trials,
                            gf *a_out, gf *b_out, int *agree_out) {
    int best = -1, best_count = 0;
    gf best_a = 0, best_b = 0;
    for (int it = 0; it < trials; ++it) {
        int i = (int)(rnd32() % (uint32_t)n);
        int j = (int)(rnd32() % (uint32_t)n);
        if (i == j || y[i] == y[j]) continue;

        gf b = gf_div(r[i] ^ r[j], y[i] ^ y[j]);
        gf a = r[i] ^ gf_mul(b, y[i]);

        int agree = 0;
        for (int k = 0; k < n; ++k)
            if ((a ^ gf_mul(b, y[k])) == r[k]) ++agree;

        if (agree > best) {
            best = agree;
            best_a = a;
            best_b = b;
            best_count = 1;
        } else if (agree == best && (a != best_a || b != best_b)) {
            ++best_count;
        }
    }
    if (best < 0 || best_count != 1) return 0;
    *a_out = best_a;
    *b_out = best_b;
    *agree_out = best;
    return 1;
}

static void shuffle_int(int *v, int n) {
    for (int i = n - 1; i > 0; --i) {
        int j = (int)(rnd32() % (uint32_t)(i + 1));
        int t = v[i]; v[i] = v[j]; v[j] = t;
    }
}

int main(int argc, char **argv) {
    unsigned seed = argc > 1 ? (unsigned)strtoul(argv[1], NULL, 0)
                             : (unsigned)time(NULL);
    int n = argc > 2 ? atoi(argv[2]) : 20000;
    int w = argc > 3 ? atoi(argv[3]) : 5000;
    int trials = argc > 4 ? atoi(argv[4]) : 500;
    rng_state = seed ? seed : 1;

    if (n <= 1 || w < 0 || w > n || trials <= 0) {
        fprintf(stderr, "usage: %s [seed] [N>=2] [error_weight 0..N] [trials>0]\n", argv[0]);
        return 2;
    }

    fprintf(stderr, "Enumerating curve points...\n");
    enumerate_points();
    if (n > npoints) {
        fprintf(stderr, "N=%d exceeds affine point count %d\n", n, npoints);
        return 2;
    }

    gf *y = calloc((size_t)n, sizeof(gf));
    gf *c = calloc((size_t)n, sizeof(gf));
    gf *r = calloc((size_t)n, sizeof(gf));
    gf *e = calloc((size_t)n, sizeof(gf));
    gf *ehat = calloc((size_t)n, sizeof(gf));
    int *perm = malloc((size_t)n * sizeof(int));
    if (!y || !c || !r || !e || !ehat || !perm) {
        fprintf(stderr, "allocation failed\n");
        return 2;
    }

    for (int i = 0; i < n; ++i) {
        y[i] = py[i];
        perm[i] = i;
    }

    gf a = (gf)(rnd32() & MASK);
    gf b = (gf)(rnd32() & MASK);
    encode(c, y, n, a, b);
    memcpy(r, c, (size_t)n * sizeof(gf));

    /* Place exactly w nonzero symbol errors at distinct coordinates. */
    shuffle_int(perm, n);
    for (int z = 0; z < w; ++z) {
        int p = perm[z];
        gf delta = rndgf_nonzero();
        e[p] = delta;
        r[p] ^= delta;
    }

    gf ar = 0, br = 0;
    int agree = 0;
    int ok = decode_consensus(r, y, n, trials, &ar, &br, &agree);

    printf("Curve: y^64+y=x^5 over GF(4096), affine points=%d (+ Q_inf)\n", npoints);
    printf("AG code: C_L(D,5Q_inf), L(5Q_inf)=<1,y>, dimension 2\n");
    printf("N=%d, injected error weight=%d, trials=%d, seed=%u\n", n, w, trials, seed);

    if (!ok) {
        printf("DECODER: FAIL (no unique best candidate found)\n");
        return 1;
    }

    encode(c, y, n, ar, br);
    int recovered_w = 0, mismatch = 0, codeword_ok = 1;
    for (int i = 0; i < n; ++i) {
        ehat[i] = r[i] ^ c[i];
        if (ehat[i]) ++recovered_w;
        if (ehat[i] != e[i]) ++mismatch;
    }
    if (ar != a || br != b) codeword_ok = 0;

    printf("original coefficients:  a=%03x b=%03x\n", a, b);
    printf("recovered coefficients: a=%03x b=%03x\n", ar, br);
    printf("agreement=%d/%d\n", agree, n);
    printf("recovered error weight=%d\n", recovered_w);
    printf("error-vector differing coordinates=%d\n", mismatch);
    printf("coefficient match: %s\n", codeword_ok ? "PASS" : "FAIL");
    printf("FULL ERROR VECTOR MATCH: %s\n", mismatch == 0 ? "PASS" : "FAIL");

    FILE *fp = fopen("recovered_error.txt", "w");
    if (!fp) {
        perror("recovered_error.txt");
        return 2;
    }
    for (int i = 0; i < n; ++i)
        fprintf(fp, "%d %03x %03x\n", i, ehat[i], e[i]);
    fclose(fp);
    printf("wrote recovered_error.txt (index recovered_E original_E)\n");

    free(y); free(c); free(r); free(e); free(ehat); free(perm);
    return mismatch == 0 ? 0 : 1;
}
