
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <limits.h>
#include <time.h>

#define MAX_M 20

/* RM(1,m) encoder: k=m+1 information bits */
static void rm_encode(uint32_t message, int m, int8_t *out)
{
    int n = 1 << m;

    for (int x = 0; x < n; x++) {
        int bit = (message & 1u)
                ^ __builtin_parity((message >> 1) & (uint32_t)x);

        out[x] = bit ? -1 : +1;
    }
}

/* Repeated RM encoder */
static void rm_dup_encode(
    uint32_t message, int m, int multiplicity, int8_t *out)
{
    int n = 1 << m;

    int8_t *base = malloc((size_t)n);
    if (!base) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    rm_encode(message, m, base);

    for (int d = 0; d < multiplicity; d++)
        memcpy(out + (size_t)d * n, base, (size_t)n);

    free(base);
}

/* Fast Walsh-Hadamard transform */
static void fwht(int32_t *a, int n)
{
    for (int len = 1; len < n; len <<= 1) {
        for (int i = 0; i < n; i += 2 * len) {
            for (int j = 0; j < len; j++) {
                int32_t x = a[i + j];
                int32_t y = a[i + j + len];

                a[i + j] = x + y;
                a[i + j + len] = x - y;
            }
        }
    }
}

/* Repeated RM decoder */
static uint32_t rm_dup_decode(
    const int8_t *received,
    int m,
    int multiplicity,
    int32_t *metric)
{
    int n = 1 << m;

    int32_t *F = calloc((size_t)n, sizeof(int32_t));
    if (!F) {
        fprintf(stderr, "allocation failed\n");
        exit(1);
    }

    /* Combine corresponding positions */
    for (int x = 0; x < n; x++) {
        int32_t sum = 0;

        for (int d = 0; d < multiplicity; d++)
            sum += received[(size_t)d * n + x];

        F[x] = sum;
    }

    fwht(F, n);

    int best = 0;
    int32_t maxval = -1;

    for (int i = 0; i < n; i++) {
        int32_t v = F[i] < 0 ? -F[i] : F[i];

        if (v > maxval) {
            maxval = v;
            best = i;
        }
    }

    if (metric)
        *metric = maxval;

    uint32_t message = (uint32_t)best << 1;

    if (F[best] < 0)
        message |= 1u;

    free(F);
    return message;
}

static void usage(const char *prog)
{
    printf("Usage:\n");
    printf("  %s m multiplicity errors [seed]\n\n", prog);
    printf("Parameters:\n");
    printf("  m             RM(1,m), 1..%d\n", MAX_M);
    printf("  multiplicity  repetition count, >= 1\n");
    printf("  errors        number of distinct positions to flip\n");
    printf("  seed          optional random seed\n\n");
    printf("Derived:\n");
    printf("  k = m+1\n");
    printf("  N = 2^m * multiplicity\n");
}

/* Parse nonnegative integer */
static int parse_int(const char *s, int *out)
{
    char *end;
    long v = strtol(s, &end, 10);

    if (*s == '\0' || *end != '\0' || v < 0 || v > INT_MAX)
        return 0;

    *out = (int)v;
    return 1;
}

int main(int argc, char **argv)
{
    if (argc < 4 || argc > 5) {
        usage(argv[0]);
        return 1;
    }

    int m, multiplicity, errors;
    int seed = (int)time(NULL);

    if (!parse_int(argv[1], &m) ||
        !parse_int(argv[2], &multiplicity) ||
        !parse_int(argv[3], &errors) ||
        (argc == 5 && !parse_int(argv[4], &seed))) {
        usage(argv[0]);
        return 1;
    }

    if (m < 1 || m > MAX_M || multiplicity < 1 ||
        errors < 0) {
        fprintf(stderr, "Invalid parameter.\n");
        return 1;
    }

    int n = 1 << m;

    if ((size_t)n * (size_t)multiplicity > SIZE_MAX / sizeof(int8_t)) {
        fprintf(stderr, "Code length overflow.\n");
        return 1;
    }

    size_t total = (size_t)n * multiplicity;

    if ((size_t)errors > total) {
        fprintf(stderr, "errors must be <= N\n");
        return 1;
    }

    if ((int64_t)multiplicity * n > INT32_MAX) {
        fprintf(stderr, "Multiplicity is too large.\n");
        return 1;
    }

    srand((unsigned)seed);

    int k = m + 1;

    int8_t *code = malloc(total);
    if (!code) {
        fprintf(stderr, "allocation failed\n");
        return 1;
    }

    uint32_t message =
        (uint32_t)rand() & ((1u << k) - 1u);

    printf("RM(1,%d) duplicated code\n", m);
    printf("Information dimension k = %d bits\n", k);
    printf("Base length             = %d\n", n);
    printf("Multiplicity            = %d\n", multiplicity);
    printf("Total code length N     = %zu\n", total);
    printf("Rate                    = %.8f\n",
           (double)k / (double)total);
    printf("Error weight            = %d\n", errors);
    printf("Random seed             = %d\n", seed);

    printf("\nOriginal message: %X\n", message);

    rm_dup_encode(message, m, multiplicity, code);

    /* Flip exactly errors distinct coordinates */
    for (int i = 0; i < errors; ) {
        size_t pos = (size_t)rand() % total;

        if (code[pos] == 0)
            continue;

        code[pos] = 0;
        i++;
    }

    /* Restore flipped positions to their opposite signs.
       Zero is used above only as a marker, so reconstruct them. */
    {
        /* Re-encode, then flip the marked coordinates. */
        int8_t *original = malloc(total);
        if (!original) {
            free(code);
            return 1;
        }

        rm_dup_encode(message, m, multiplicity, original);

        for (size_t i = 0; i < total; i++) {
            if (code[i] == 0)
                code[i] = -original[i];
        }

        free(original);
    }

    int32_t metric;
    uint32_t decoded =
        rm_dup_decode(code, m, multiplicity, &metric);

    printf("Decoded message:  %X\n", decoded);
    printf("Metric:           %d\n", metric);
    printf("Result: %s\n", message == decoded ? "PASS" : "FAIL");

    free(code);
    return 0;
}
