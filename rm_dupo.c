
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define RM_N 128
#define RM_K 8

// parity calculation
static int parity8(uint8_t x)
{
    return __builtin_parity((unsigned int)x);
}

// --------------------------------------------------
// RM(1,7) encoder
//
// msg:
//   bit 0   : constant term
//   bits 1-7: linear coefficients
//
// c[x] = m0 XOR parity((msg >> 1) & x)
// --------------------------------------------------

void rm_encode(uint8_t msg, uint8_t out[RM_N])
{
    int i;

    for (i = 0; i < RM_N; i++) {
        out[i] = (msg & 1) ^ parity8((msg >> 1) & i);
    }
}

// --------------------------------------------------
// Duplicated RM encoder
//
// out contains multiplicity consecutive copies
// --------------------------------------------------

void rm_dup_encode(
    uint8_t msg,
    uint8_t *out,
    int multiplicity)
{
    uint8_t base[RM_N];
    int d;

    rm_encode(msg, base);

    for (d = 0; d < multiplicity; d++) {
        for (int i = 0; i < RM_N; i++) {
            out[d * RM_N + i] = base[i];
        }
    }
}

// --------------------------------------------------
// Fast Walsh-Hadamard Transform
// --------------------------------------------------

static void fwht(int32_t *a, int n)
{
    int len, i, j;

    for (len = 1; len < n; len <<= 1) {
        for (i = 0; i < n; i += 2 * len) {
            for (j = 0; j < len; j++) {
                int32_t x = a[i + j];
                int32_t y = a[i + j + len];

                a[i + j]       = x + y;
                a[i + j + len] = x - y;
            }
        }
    }
}

// --------------------------------------------------
// Duplicated RM decoder
//
// Input:
//   received: multiplicity * 128 bits
//
// Output:
//   recovered 8-bit message
//
// metric:
//   absolute value of maximum correlation
// --------------------------------------------------

uint8_t rm_dup_decode(
    const uint8_t *received,
    int multiplicity,
    int32_t *metric)
{
    int32_t F[RM_N] = {0};

    // Combine duplicated bits as soft information
    for (int i = 0; i < RM_N; i++) {
        for (int d = 0; d < multiplicity; d++) {
            F[i] += received[d * RM_N + i] ? -1 : 1;
        }
    }

    // Fast Hadamard transform
    fwht(F, RM_N);

    // Find maximum absolute correlation
    int best = 0;
    int32_t maxval = -1;

    for (int i = 0; i < RM_N; i++) {
        int32_t v = F[i] < 0 ? -F[i] : F[i];

        if (v > maxval) {
            maxval = v;
            best = i;
        }
    }

    if (metric != NULL)
        *metric = maxval;

    // Recover linear coefficients and constant bit
    uint8_t msg = (uint8_t)(best << 1);

    if (F[best] < 0)
        msg |= 1;

    return msg;
}

// --------------------------------------------------
// Test
// --------------------------------------------------

int main(void)
{
    int multiplicity = 3;

    uint8_t message = 0xA5;

    uint8_t *code = malloc(RM_N * multiplicity);

    if (!code)
        return 1;

    rm_dup_encode(message, code, multiplicity);

    printf("Message : %02X\n", message);

    printf("Encoded (%d bits):\n",
           RM_N * multiplicity);

    for (int i = 0; i < RM_N * multiplicity; i++) {
        printf("%d", code[i]);
        if ((i + 1) % 64 == 0)
            printf("\n");
    }

    // Introduce some errors for testing
    for (int i = 0; i < 20; i++) {
        int pos = (i * 17 + 3) % (RM_N * multiplicity);
        code[pos] ^= 1;
    }

    int32_t metric;

    uint8_t decoded =
        rm_dup_decode(code, multiplicity, &metric);

    printf("\nOriginal : %02X\n", message);
    printf("Decoded  : %02X\n", decoded);
    printf("Metric   : %d\n", metric);

    printf("Result   : %s\n",
           message == decoded ? "PASS" : "FAIL");

    free(code);

    return 0;
}
