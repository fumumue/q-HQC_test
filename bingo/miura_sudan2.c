
/*
 * miura_hqc_ag.c
 *
 * Miura-curve AG code + HQC-shaped masking experiment
 *
 * Curve:
 *     y^64 + y = x^5 over GF(2^12)
 *
 * Field:
 *     GF(4096), polynomial 0x1053
 *
 * AG code:
 *     C = { (a + b*y(P))_P : a,b in GF(4096) }
 *
 * L(5 P_inf) = span{1,y}
 *
 * Encryption:
 *     s = x + h o y
 *     u = r1 + h o M
 *     v = M + s o M + e
 *
 * Decryption:
 *     t = v + u o y
 *       = M + x o M + y o r1 + e
 *
 * IMPORTANT:
 *   - o denotes coordinate-wise multiplication.
 *   - This is NOT the cyclic-convolution construction
 *     in the original q_hqc_rs256.c.
 *   - The decoder is a heuristic candidate-search decoder,
 *     NOT a Sudan/GS interpolation decoder.
 *   - This program is an educational experiment, not
 *     a secure cryptographic implementation.
 *
 * Build:
 *   cc -O2 -std=c11 -Wall -Wextra miura_hqc_ag.c -o miura_hqc_ag
 */

#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <inttypes.h>

#define Q       4096
#define N       20224
#define POLY    0x1053

#define ANCHOR_GROUPS 64
#define CHECK_GROUPS  32

#define HASH_SIZE (1u << 17)

/* Sparse weights for the masking vectors. */
#define SECRET_X_WEIGHT 12
#define SECRET_Y_WEIGHT 12
#define PUBLIC_H_WEIGHT 24
#define RANDOM_R1_WEIGHT 12

/* Error weight: 50 percent of the AG code length. */
#define ERROR_WEIGHT (N / 2)

/* ---------------------------------------------------------
 * GF(2^12)
 * --------------------------------------------------------- */

static uint16_t gf_mul(uint16_t a, uint16_t b)
{
    uint16_t r = 0;

    for (int i = 0; i < 12; i++) {
        if (b & 1)
            r ^= a;

        b >>= 1;
        a <<= 1;

        if (a & 0x1000)
            a ^= POLY;
    }

    return r & 0x0fff;
}

static uint16_t gf_pow(uint16_t a, unsigned int e)
{
    uint16_t r = 1;

    while (e) {
        if (e & 1)
            r = gf_mul(r, a);

        a = gf_mul(a, a);
        e >>= 1;
    }

    return r;
}

static uint16_t gf_inv(uint16_t a)
{
    if (a == 0)
        return 0;

    return gf_pow(a, Q - 2);
}

static uint16_t gf_div(uint16_t a, uint16_t b)
{
    if (b == 0)
        return 0;

    return gf_mul(a, gf_inv(b));
}

/* ---------------------------------------------------------
 * Small deterministic PRNG
 *
 * This is NOT a cryptographic random generator.
 * It is used only to make experiments reproducible.
 * --------------------------------------------------------- */

static uint64_t rng_state = UINT64_C(0x9e3779b97f4a7c15);

static uint32_t rng32(void)
{
    uint64_t x = rng_state;

    x ^= x >> 12;
    x ^= x << 25;
    x ^= x >> 27;

    rng_state = x;

    return (uint32_t)((x * UINT64_C(2685821657736338717)) >> 32);
}

static uint16_t random_gf(void)
{
    return (uint16_t)(rng32() & 0x0fff);
}

/* ---------------------------------------------------------
 * Miura curve point enumeration
 *
 * y^64 + y = x^5
 *
 * We enumerate all affine points.
 * --------------------------------------------------------- */

typedef struct {
    uint16_t x[N];
    uint16_t y[N];

    int offset[Q];
    int count[Q];

    int n;
} CurvePoints;

static int enumerate_curve(CurvePoints *C)
{
    uint16_t x5[Q];
    uint16_t trace[Q];

    memset(C, 0, sizeof(*C));

    for (int x = 0; x < Q; x++)
        x5[x] = gf_pow((uint16_t)x, 5);

    for (int y = 0; y < Q; y++) {
        uint16_t y64 = gf_pow((uint16_t)y, 64);
        trace[y] = y64 ^ (uint16_t)y;
    }

    int n = 0;

    for (int y = 0; y < Q; y++) {
        C->offset[y] = n;

        for (int x = 0; x < Q; x++) {
            if (x5[x] == trace[y]) {
                if (n >= N) {
                    fprintf(stderr,
                            "ERROR: too many curve points\n");
                    return -1;
                }

                C->x[n] = (uint16_t)x;
                C->y[n] = (uint16_t)y;

                n++;
                C->count[y]++;
            }
        }
    }

    C->n = n;

    return n;
}

/* ---------------------------------------------------------
 * Vector operations
 * --------------------------------------------------------- */

static void vec_zero(uint16_t *v)
{
    memset(v, 0, N * sizeof(uint16_t));
}

static void vec_add(
    uint16_t *out,
    const uint16_t *a,
    const uint16_t *b)
{
    for (int i = 0; i < N; i++)
        out[i] = a[i] ^ b[i];
}

static void vec_mul(
    uint16_t *out,
    const uint16_t *a,
    const uint16_t *b)
{
    for (int i = 0; i < N; i++)
        out[i] = gf_mul(a[i], b[i]);
}

static int vec_weight(const uint16_t *v)
{
    int w = 0;

    for (int i = 0; i < N; i++)
        if (v[i] != 0)
            w++;

    return w;
}

static int vec_distance(
    const uint16_t *a,
    const uint16_t *b)
{
    int d = 0;

    for (int i = 0; i < N; i++)
        if (a[i] != b[i])
            d++;

    return d;
}

/* ---------------------------------------------------------
 * Exact-weight sparse vector generation
 *
 * The positions are selected without replacement.
 * --------------------------------------------------------- */

static void make_sparse(
    uint16_t *v,
    int weight)
{
    int *positions = malloc(N * sizeof(int));

    if (!positions) {
        fprintf(stderr, "malloc failed\n");
        exit(1);
    }

    for (int i = 0; i < N; i++)
        positions[i] = i;

    vec_zero(v);

    for (int i = 0; i < weight; i++) {
        int j = i + (int)(rng32() % (uint32_t)(N - i));

        int tmp = positions[i];
        positions[i] = positions[j];
        positions[j] = tmp;

        uint16_t z;

        do {
            z = random_gf();
        } while (z == 0);

        v[positions[i]] = z;
    }

    free(positions);
}

/* ---------------------------------------------------------
 * Exact-weight error vector
 * --------------------------------------------------------- */

static void make_error(
    uint16_t *e,
    int weight)
{
    make_sparse(e, weight);
}

/* ---------------------------------------------------------
 * AG encoding
 *
 * M(P) = a + b*y(P)
 * --------------------------------------------------------- */

static void ag_encode(
    uint16_t *M,
    const CurvePoints *C,
    uint16_t a,
    uint16_t b)
{
    for (int i = 0; i < C->n; i++) {
        M[i] = a ^ gf_mul(b, C->y[i]);
    }
}

/* ---------------------------------------------------------
 * Decoder candidate hash table
 *
 * A candidate is represented by (a,b).
 * Packed key = a*4096+b+1.
 * --------------------------------------------------------- */

typedef struct {
    uint32_t hash[HASH_SIZE];

    uint32_t *candidate;
    int count;
    int capacity;
} CandidateSet;

static void candidates_init(CandidateSet *S)
{
    memset(S->hash, 0, sizeof(S->hash));

    S->capacity = 65536;
    S->count = 0;

    S->candidate =
        malloc((size_t)S->capacity * sizeof(uint32_t));

    if (!S->candidate) {
        fprintf(stderr, "candidate allocation failed\n");
        exit(1);
    }
}

static void candidates_free(CandidateSet *S)
{
    free(S->candidate);
}

static int candidates_insert(
    CandidateSet *S,
    uint16_t a,
    uint16_t b)
{
    uint32_t key =
        ((uint32_t)a * Q + (uint32_t)b) + 1;

    uint32_t h =
        (key * UINT32_C(2654435761)) &
        (HASH_SIZE - 1);

    for (uint32_t step = 0; step < HASH_SIZE; step++) {
        uint32_t pos = (h + step) & (HASH_SIZE - 1);

        if (S->hash[pos] == key)
            return 0;

        if (S->hash[pos] == 0) {
            S->hash[pos] = key;

            if (S->count >= S->capacity) {
                int newcap = S->capacity * 2;

                uint32_t *p =
                    realloc(S->candidate,
                            (size_t)newcap *
                            sizeof(uint32_t));

                if (!p) {
                    fprintf(stderr,
                            "candidate realloc failed\n");
                    exit(1);
                }

                S->candidate = p;
                S->capacity = newcap;
            }

            S->candidate[S->count++] = key;
            return 1;
        }
    }

    return 0;
}

/* ---------------------------------------------------------
 * Candidate verification
 *
 * A candidate is first tested on 32 y-fibres.
 *
 * A fibre is accepted if at least one of its received
 * coordinates agrees with the candidate.
 *
 * This is a heuristic filter, not a decoding theorem.
 * --------------------------------------------------------- */

static int candidate_passes(
    uint16_t a,
    uint16_t b,
    const uint16_t *received,
    const CurvePoints *C,
    const int *check_y)
{
    int matches = 0;

    for (int k = 0; k < CHECK_GROUPS; k++) {
        int y = check_y[k];

        uint16_t expected =
            a ^ gf_mul(b, (uint16_t)y);

        int start = C->offset[y];
        int count = C->count[y];

        int found = 0;

        for (int j = 0; j < count; j++) {
            int pos = start + j;

            if (received[pos] == expected) {
                found = 1;
                break;
            }
        }

        if (found)
            matches++;
    }

    /*
     * A true candidate should usually match most check
     * fibres even when individual coordinates are noisy.
     *
     * The threshold is deliberately much lower than
     * the expected number of matches at 50% random noise.
     */
    return matches >= 8;
}

/* ---------------------------------------------------------
 * Heuristic list decoder
 *
 * 1. Select 64 fibres as anchor groups.
 * 2. Generate candidates from pairs of received values
 *    in two different anchor fibres.
 * 3. Filter candidates using 32 other fibres.
 * 4. Evaluate surviving candidates over all coordinates.
 *
 * This does not implement Sudan interpolation.
 * --------------------------------------------------------- */

static int miura_candidate_decode(
    const uint16_t *received,
    const CurvePoints *C,
    uint16_t *best_a,
    uint16_t *best_b,
    int *best_distance,
    int *candidate_count)
{
    int anchor_y[ANCHOR_GROUPS];
    int check_y[CHECK_GROUPS];

    int na = 0;
    int nc = 0;

    /*
     * Use fibres with five affine points.
     *
     * For this curve, nonzero trace values have five
     * fifth roots in GF(4096).
     */
    for (int y = 0; y < Q; y++) {
        if (C->count[y] == 5) {
            if (na < ANCHOR_GROUPS)
                anchor_y[na++] = y;
            else if (nc < CHECK_GROUPS)
                check_y[nc++] = y;

            if (na == ANCHOR_GROUPS &&
                nc == CHECK_GROUPS)
                break;
        }
    }

    if (na != ANCHOR_GROUPS ||
        nc != CHECK_GROUPS) {
        fprintf(stderr,
                "Not enough five-point fibres\n");
        return -1;
    }

    CandidateSet S;
    candidates_init(&S);

    /*
     * Generate candidates from pairs of anchor fibres.
     */
    for (int i = 0; i < ANCHOR_GROUPS; i++) {
        int y1 = anchor_y[i];

        int start1 = C->offset[y1];
        int count1 = C->count[y1];

        for (int j = i + 1; j < ANCHOR_GROUPS; j++) {
            int y2 = anchor_y[j];

            int start2 = C->offset[y2];
            int count2 = C->count[y2];

            uint16_t denominator =
                (uint16_t)(y1 ^ y2);

            uint16_t invden = gf_inv(denominator);

            for (int p = 0; p < count1; p++) {
                uint16_t z1 =
                    received[start1 + p];

                for (int q = 0; q < count2; q++) {
                    uint16_t z2 =
                        received[start2 + q];

                    /*
                     * z1 = a + b*y1
                     * z2 = a + b*y2
                     *
                     * Therefore:
                     * b = (z1+z2)/(y1+y2)
                     * a = z1+b*y1
                     */

                    uint16_t b =
                        gf_mul((uint16_t)(z1 ^ z2),
                               invden);

                    uint16_t a =
                        z1 ^ gf_mul(b, (uint16_t)y1);

                    if (!candidate_passes(
                            a, b,
                            received, C,
                            check_y))
                        continue;

                    candidates_insert(&S, a, b);
                }
            }
        }
    }

    /*
     * Full-distance evaluation.
     */
    int best = C->n + 1;
    uint16_t chosen_a = 0;
    uint16_t chosen_b = 0;

    for (int k = 0; k < S.count; k++) {
        uint32_t key = S.candidate[k] - 1;

        uint16_t a = (uint16_t)(key / Q);
        uint16_t b = (uint16_t)(key % Q);

        int distance = 0;

        for (int i = 0; i < C->n; i++) {
            uint16_t expected =
                a ^ gf_mul(b, C->y[i]);

            if (received[i] != expected)
                distance++;
        }

        if (distance < best) {
            best = distance;
            chosen_a = a;
            chosen_b = b;
        }
    }

    *candidate_count = S.count;

    candidates_free(&S);

    if (best > C->n)
        return -1;

    *best_a = chosen_a;
    *best_b = chosen_b;
    *best_distance = best;

    return 0;
}

/* ---------------------------------------------------------
 * Print helpers
 * --------------------------------------------------------- */

static void print_symbol(
    const char *name,
    uint16_t x)
{
    printf("%-22s = 0x%03X\n", name, x);
}

static void print_vector_sample(
    const char *name,
    const uint16_t *v,
    int count)
{
    printf("%s [first %d coordinates]:\n",
           name, count);

    for (int i = 0; i < count; i++) {
        printf("%03X", v[i]);

        if (i + 1 != count)
            printf(" ");

        if ((i + 1) % 16 == 0)
            printf("\n");
    }

    if (count % 16 != 0)
        printf("\n");
}

/* ---------------------------------------------------------
 * Main
 * --------------------------------------------------------- */

int main(void)
{
    printf("============================================\n");
    printf(" Miura AG / HQC-shaped experiment\n");
    printf("============================================\n\n");

    /*
     * Allocate all vectors.
     */
    uint16_t *X  = calloc(N, sizeof(uint16_t));
    uint16_t *Y  = calloc(N, sizeof(uint16_t));
    uint16_t *H  = calloc(N, sizeof(uint16_t));
    uint16_t *R1 = calloc(N, sizeof(uint16_t));
    uint16_t *E  = calloc(N, sizeof(uint16_t));

    uint16_t *S  = calloc(N, sizeof(uint16_t));
    uint16_t *U  = calloc(N, sizeof(uint16_t));
    uint16_t *V  = calloc(N, sizeof(uint16_t));
    uint16_t *M  = calloc(N, sizeof(uint16_t));
    uint16_t *T  = calloc(N, sizeof(uint16_t));

    uint16_t *tmp1 = calloc(N, sizeof(uint16_t));
    uint16_t *tmp2 = calloc(N, sizeof(uint16_t));

    if (!X || !Y || !H || !R1 || !E ||
        !S || !U || !V || !M || !T ||
        !tmp1 || !tmp2) {
        fprintf(stderr, "vector allocation failed\n");
        return 1;
    }

    /*
     * Enumerate the Miura curve.
     */
    CurvePoints *C = malloc(sizeof(CurvePoints));

    if (!C) {
        fprintf(stderr, "curve allocation failed\n");
        return 1;
    }

    printf("[1] Enumerating curve points...\n");

    int n = enumerate_curve(C);

    if (n < 0)
        return 1;

    printf("Affine point count = %d\n", n);

    if (n != N) {
        printf("WARNING: expected %d points, got %d\n",
               N, n);
        printf("The decoder parameters may need adjustment.\n");
        return 1;
    }

    printf("Expected affine point count confirmed.\n\n");

    /*
     * Verify the fibre structure.
     */
    int fibre1 = 0;
    int fibre5 = 0;

    for (int y = 0; y < Q; y++) {
        if (C->count[y] == 1)
            fibre1++;

        if (C->count[y] == 5)
            fibre5++;
    }

    printf("Number of one-point fibres = %d\n", fibre1);
    printf("Number of five-point fibres = %d\n\n", fibre5);

    /*
     * Generate the two-symbol plaintext.
     */
    uint16_t a = random_gf();
    uint16_t b = random_gf();

    printf("[2] Plaintext\n");

    print_symbol("message a", a);
    print_symbol("message b", b);

    /*
     * Generate the secret and random vectors.
     */
    make_sparse(X, SECRET_X_WEIGHT);
    make_sparse(Y, SECRET_Y_WEIGHT);
    make_sparse(H, PUBLIC_H_WEIGHT);
    make_sparse(R1, RANDOM_R1_WEIGHT);

    /*
     * Generate the error vector.
     */
    make_error(E, ERROR_WEIGHT);

    /*
     * Encode the plaintext using the Miura AG code.
     */
    ag_encode(M, C, a, b);

    printf("\n[3] AG encoding\n");

    printf("Code length             = %d\n", N);
    printf("Message dimension       = 2\n");
    printf("Field size              = %d\n", Q);
    printf("AG codeword weight      = %d\n", vec_weight(M));

    /*
     * Public key:
     *
     * S = X + H o Y
     */
    vec_mul(tmp1, H, Y);
    vec_add(S, X, tmp1);

    printf("\n[4] Key generation\n");

    printf("weight(X)               = %d\n",
           vec_weight(X));

    printf("weight(Y)               = %d\n",
           vec_weight(Y));

    printf("weight(H)               = %d\n",
           vec_weight(H));

    printf("weight(S)               = %d\n",
           vec_weight(S));

    printf("Public key consists of H and S.\n");

    /*
     * Encryption:
     *
     * U = R1 + H o M
     * V = M + S o M + E
     */
    vec_mul(tmp1, H, M);
    vec_add(U, R1, tmp1);

    vec_mul(tmp1, S, M);
    vec_add(tmp2, M, tmp1);
    vec_add(V, tmp2, E);

    printf("\n[5] Encryption\n");

    printf("weight(R1)              = %d\n",
           vec_weight(R1));

    printf("weight(E)               = %d\n",
           vec_weight(E));

    printf("weight(U)               = %d\n",
           vec_weight(U));

    printf("weight(V)               = %d\n",
           vec_weight(V));

    printf("Ciphertext consists of U and V.\n");

    /*
     * Decryption:
     *
     * T = V + U o Y
     */
    vec_mul(tmp1, U, Y);
    vec_add(T, V, tmp1);

    printf("\n[6] Decryption preprocessing\n");

    /*
     * Expected relation:
     *
     * T = M + X o M + Y o R1 + E
     */
    vec_mul(tmp1, X, M);
    vec_mul(tmp2, Y, R1);

    vec_add(tmp1, tmp1, tmp2);
    vec_add(tmp1, tmp1, E);

    /*
     * tmp1 now contains the predicted residual.
     *
     * Verify:
     * T + M = predicted residual
     */
    vec_add(tmp2, T, M);

    int algebra_ok =
        (memcmp(tmp1, tmp2,
                N * sizeof(uint16_t)) == 0);

    printf("HQC-shaped algebra check = %s\n",
           algebra_ok ? "PASS" : "FAIL");

    vec_mul(tmp2, X, M);

    printf("weight(X o M)          = %d\n",
       vec_weight(tmp2));

    vec_mul(tmp2, Y, R1);

    printf("weight(Y o R1)         = %d\n",
       vec_weight(tmp2));

    printf("weight(E)              = %d\n",
       vec_weight(E));
           /*
     * Compute actual residual weight.
     */
    int residual_weight = vec_distance(T, M);

    printf("Actual residual weight  = %d\n",
           residual_weight);

    printf("Residual rate           = %.4f\n",
           (double)residual_weight / (double)N);

    /*
     * Decode the AG codeword.
     */
    printf("\n[7] Miura AG candidate decoding\n");

    uint16_t decoded_a = 0;
    uint16_t decoded_b = 0;

    int decoded_distance = 0;
    int candidate_count = 0;

    int status = miura_candidate_decode(
        T,
        C,
        &decoded_a,
        &decoded_b,
        &decoded_distance,
        &candidate_count
    );

    printf("Surviving candidates    = %d\n",
           candidate_count);

    if (status != 0) {
        printf("Decoder did not find a candidate.\n");
    } else {
        printf("Decoded a               = 0x%03X\n",
               decoded_a);

        printf("Decoded b               = 0x%03X\n",
               decoded_b);

        printf("Decoded distance        = %d\n",
               decoded_distance);

        /*
         * Check plaintext recovery.
         */
        int success =
            (decoded_a == a && decoded_b == b);

        printf("\n[8] Plaintext verification\n");

        printf("Original a              = 0x%03X\n", a);
        printf("Recovered a             = 0x%03X\n", decoded_a);

        printf("Original b              = 0x%03X\n", b);
        printf("Recovered b             = 0x%03X\n", decoded_b);

        printf("Plaintext recovery      = %s\n",
               success ? "SUCCESS" : "FAIL");

        printf("Distance from received  = %d\n",
               decoded_distance);
    }

    /*
     * Display sample coordinates.
     */
    printf("\n[9] Vector samples\n");

    print_vector_sample("M", M, 32);
    print_vector_sample("U", U, 32);
    print_vector_sample("V", V, 32);
    print_vector_sample("T", T, 32);
    print_vector_sample("E", E, 32);

    /*
     * Cleanup.
     */
    free(X);
    free(Y);
    free(H);
    free(R1);
    free(E);

    free(S);
    free(U);
    free(V);
    free(M);
    free(T);

    free(tmp1);
    free(tmp2);

    free(C);

    printf("\n============================================\n");
    printf(" Experiment finished.\n");
    printf("============================================\n");

    return 0;
}
