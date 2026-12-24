/*
 * golay.c
 *
 * Binary Golay code [23, 12, 7]
 *
 * Cyclic generator polynomial:
 *   g(x) = x^11 + x^9 + x^7 + x^6 + x^5 + x + 1
 *
 * Encoding:
 *   c(x) = m(x) g(x)
 *
 * Decoding:
 *   Syndrome lookup for all error patterns of weight 0, 1, 2, or 3.
 *   The binary Golay [23,12,7] code is perfect, so these 2048 patterns
 *   correspond to all 2^11 syndromes.
 *
 * Build:
 *   cc -O2 -std=c11 -Wall -Wextra -Wpedantic golay.c -o golay
 *
 * Run:
 *   ./golay [message [error_mask]]
 *
 *   message   : 12-bit integer (0..4095; decimal or 0x-prefixed)
 *   error_mask: 23-bit integer (0..0x7fffff; decimal or 0x-prefixed)
 *
 * If omitted, a small demonstration is run.
 *
 * Note:
 *   Guaranteed correction is up to 3 bit errors. For more than 3 errors,
 *   a syndrome decoder can miscorrect to another valid codeword.
 */

#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define GOLAY_N          23u
#define GOLAY_K          12u
#define GOLAY_T           3u
#define GOLAY_WORD_MASK  UINT32_C(0x7fffff)
#define GOLAY_MSG_MASK   UINT32_C(0x000fff)
#define GOLAY_GEN        UINT32_C(0x000ae3) /* x^11+x^9+x^7+x^6+x^5+x+1 */
#define SYNDROME_COUNT   (1u << (GOLAY_N - GOLAY_K))

static int32_t syndrome_table[SYNDROME_COUNT];

/* Hamming weight of a 23-bit word. */
static unsigned popcount23(uint32_t x)
{
    unsigned count = 0;
    while (x != 0u) {
        x &= x - 1u;
        ++count;
    }
    return count;
}

/* Polynomial remainder modulo the Golay generator polynomial. */
static uint32_t syndrome(uint32_t word)
{
    int bit;

    for (bit = (int)GOLAY_N - 1; bit >= (int)GOLAY_K - 1; --bit) {
        if ((word & (UINT32_C(1) << bit)) != 0u) {
            word ^= GOLAY_GEN << (bit - ((int)GOLAY_K - 1));
        }
    }
    return word & ((UINT32_C(1) << (GOLAY_N - GOLAY_K)) - 1u);
}

/* Encode a 12-bit message as a 23-bit cyclic Golay codeword. */
static uint32_t golay_encode(uint32_t message)
{
    uint32_t shifted_message;

    message &= GOLAY_MSG_MASK;
    shifted_message = message << (GOLAY_N - GOLAY_K);

    /* Systematic cyclic encoding: c(x) = x^11 m(x) + remainder. */
    return (shifted_message ^ syndrome(shifted_message)) & GOLAY_WORD_MASK;
}

/* Insert one correctable error pattern into the syndrome table. */
static int add_error_pattern(uint32_t error)
{
    uint32_t s = syndrome(error);

    if (syndrome_table[s] != -1) {
        return 0; /* Unexpected collision: table construction is invalid. */
    }
    syndrome_table[s] = (int32_t)error;
    return 1;
}

/*
 * Build the complete standard array's coset-leader table.
 * There are exactly:
 *   C(23,0)+C(23,1)+C(23,2)+C(23,3) = 2048
 * error patterns of weight at most 3.
 */
static int build_syndrome_table(void)
{
    unsigned i, j, k;

    for (i = 0; i < SYNDROME_COUNT; ++i) {
        syndrome_table[i] = -1;
    }

    if (!add_error_pattern(0u)) {
        return 0;
    }

    for (i = 0; i < GOLAY_N; ++i) {
        if (!add_error_pattern(UINT32_C(1) << i)) {
            return 0;
        }
    }

    for (i = 0; i < GOLAY_N; ++i) {
        for (j = i + 1; j < GOLAY_N; ++j) {
            uint32_t error = (UINT32_C(1) << i) | (UINT32_C(1) << j);
            if (!add_error_pattern(error)) {
                return 0;
            }
        }
    }

    for (i = 0; i < GOLAY_N; ++i) {
        for (j = i + 1; j < GOLAY_N; ++j) {
            for (k = j + 1; k < GOLAY_N; ++k) {
                uint32_t error = (UINT32_C(1) << i)
                               | (UINT32_C(1) << j)
                               | (UINT32_C(1) << k);
                if (!add_error_pattern(error)) {
                    return 0;
                }
            }
        }
    }

    for (i = 0; i < SYNDROME_COUNT; ++i) {
        if (syndrome_table[i] < 0) {
            return 0;
        }
    }
    return 1;
}

/* Decode a received 23-bit word using its syndrome. */
static int golay_decode(uint32_t received,
                        uint32_t *corrected,
                        uint32_t *estimated_error)
{
    uint32_t s = syndrome(received);
    int32_t leader = syndrome_table[s];

    if (leader < 0) {
        return 0;
    }

    *estimated_error = (uint32_t)leader;
    *corrected = (received ^ *estimated_error) & GOLAY_WORD_MASK;
    return syndrome(*corrected) == 0u;
}

static int parse_uint(const char *text, uint32_t *value)
{
    char *end = NULL;
    unsigned long parsed;

    errno = 0;
    parsed = strtoul(text, &end, 0);
    if (errno != 0 || end == text || *end != '\0'
        || parsed > UINT32_MAX) {
        return 0;
    }

    *value = (uint32_t)parsed;
    return 1;
}

static void print_usage(const char *program)
{
    printf("Usage: %s [message [error_mask]]\n", program);
    printf("  message    12-bit integer (0..4095)\n");
    printf("  error_mask 23-bit integer (0..0x7fffff)\n");
    printf("Example: %s 0xA53 0x0008082\n", program);
}

int main(int argc, char **argv)
{
    uint32_t message = UINT32_C(0x0a53);
    uint32_t error_mask = (UINT32_C(1) << 1)
                        | (UINT32_C(1) << 7)
                        | (UINT32_C(1) << 19);
    uint32_t codeword, received, corrected, estimated_error;
    uint32_t decoded_message;

    if (argc > 1 && (argv[1][0] == '-' )) {
        if (argv[1][1] == 'h' && argv[1][2] == '\0') {
            print_usage(argv[0]);
            return EXIT_SUCCESS;
        }
        print_usage(argv[0]);
        return EXIT_FAILURE;
    }

    if (argc > 3) {
        print_usage(argv[0]);
        return EXIT_FAILURE;
    }
    if (argc >= 2 && !parse_uint(argv[1], &message)) {
        fprintf(stderr, "Invalid message value: %s\n", argv[1]);
        return EXIT_FAILURE;
    }
    if (argc >= 3 && !parse_uint(argv[2], &error_mask)) {
        fprintf(stderr, "Invalid error mask: %s\n", argv[2]);
        return EXIT_FAILURE;
    }
    if (message > GOLAY_MSG_MASK) {
        fprintf(stderr, "Message must be in the range 0..4095.\n");
        return EXIT_FAILURE;
    }
    if ((error_mask & ~GOLAY_WORD_MASK) != 0u) {
        fprintf(stderr, "Error mask must fit in 23 bits.\n");
        return EXIT_FAILURE;
    }

    if (!build_syndrome_table()) {
        fprintf(stderr, "Failed to construct the 2048-entry syndrome table.\n");
        return EXIT_FAILURE;
    }

    codeword = golay_encode(message);
    received = (codeword ^ error_mask) & GOLAY_WORD_MASK;

    if (!golay_decode(received, &corrected, &estimated_error)) {
        fprintf(stderr, "Decoding failed: syndrome table lookup was incomplete.\n");
        return EXIT_FAILURE;
    }

    decoded_message = (corrected >> (GOLAY_N - GOLAY_K)) & GOLAY_MSG_MASK;

    printf("Binary Golay code [23,12,7]\n");
    printf("generator       = 0x%04" PRIx32 "\n", GOLAY_GEN);
    printf("message         = 0x%03" PRIx32 "\n", message);
    printf("codeword        = 0x%06" PRIx32 "\n", codeword);
    printf("error_mask      = 0x%06" PRIx32 " (weight %u)\n",
           error_mask, popcount23(error_mask));
    printf("received        = 0x%06" PRIx32 "\n", received);
    printf("syndrome        = 0x%03" PRIx32 "\n", syndrome(received));
    printf("estimated_error = 0x%06" PRIx32 " (weight %u)\n",
           estimated_error, popcount23(estimated_error));
    printf("corrected       = 0x%06" PRIx32 "\n", corrected);
    printf("decoded_message = 0x%03" PRIx32 "\n", decoded_message);
    printf("message_check   = %s\n",
           decoded_message == message ? "PASS" : "FAIL");
    printf("codeword_check  = %s\n",
           corrected == codeword ? "PASS" : "FAIL");

    return (decoded_message == message && corrected == codeword)
         ? EXIT_SUCCESS : EXIT_FAILURE;
}
