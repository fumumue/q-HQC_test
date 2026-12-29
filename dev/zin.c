
/*
 * hqc_prime_weight_test.c
 *
 * Experimental test of:
 * N = x*r2 - y*r1 + m
 *
 * F_20023[X]/(X^20011 - 1)
 *
 * Compile:
 * cc -O2 -std=c11 -Wall -Wextra \
 *    hqc_prime_weight_test.c -o hqc_prime_weight_test
 *
 * Run:
 * ./hqc_prime_weight_test 100
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define P 20023
#define N 20011
#define W 100

static uint32_t a[N], b[N], x[N], y[N];
static uint32_t r1[N], r2[N], m[N];
static uint32_t tmp[N], result[N];

static uint32_t mod_add(uint32_t a, uint32_t b)
{
    return (a + b) % P;
}

static uint32_t mod_sub(uint32_t a, uint32_t b)
{
    return (a + P - b) % P;
}

static uint32_t mod_mul(uint32_t a, uint32_t b)
{
    return (uint32_t)(((uint64_t)a * b) % P);
}

/* Generate a vector with exactly W nonzero positions. */
static void sparse_vector(uint32_t *v)
{
    int pos[N];

    memset(v, 0, sizeof(uint32_t) * N);

    for (int i = 0; i < N; i++)
        pos[i] = i;

    for (int i = 0; i < W; i++) {
        int j = i + rand() % (N - i);
        int t = pos[i];
        pos[i] = pos[j];
        pos[j] = t;

        v[pos[i]] = 1 + rand() % (P - 1);
    }
}

/* Cyclic convolution modulo X^N - 1. */
static void convolution(
    const uint32_t *a,
    const uint32_t *b,
    uint32_t *out)
{
    memset(out, 0, sizeof(uint32_t) * N);

    for (int i = 0; i < N; i++) {
        if (!a[i]) continue;

        for (int j = 0; j < N; j++) {
            if (!b[j]) continue;

            int k = i + j;
            if (k >= N) k -= N;

            uint32_t v = mod_mul(a[i], b[j]);
            out[k] = mod_add(out[k], v);
        }
    }
}

static int weight(const uint32_t *v)
{
    int w = 0;

    for (int i = 0; i < N; i++)
        if (v[i]) w++;

    return w;
}

static void one_trial(void)
{
    sparse_vector(x);
    sparse_vector(y);
    sparse_vector(r1);
    sparse_vector(r2);
    sparse_vector(m);

    convolution(x, r2, a);
    convolution(y, r1, b);

    for (int i = 0; i < N; i++) {
        tmp[i] = mod_sub(a[i], b[i]);
        result[i] = mod_add(tmp[i], m[i]);
    }
}

int main(int argc, char **argv)
{
    int trials = 100;

    if (argc > 1) {
        trials = atoi(argv[1]);
        if (trials < 1) return 1;
    }

    srand(1234567);

    long long total = 0;
    int minimum = N;
    int maximum = 0;
    int success5800 = 0;
    int success10005 = 0;

    printf("F_%d, cyclic length %d\n", P, N);
    printf("Weights: x=y=r1=r2=m=%d\n\n", W);

    for (int t = 0; t < trials; t++) {
        one_trial();

        int nw = weight(result);

        total += nw;
        if (nw < minimum) minimum = nw;
        if (nw > maximum) maximum = nw;

        if (nw <= 5800) success5800++;
        if (nw <= 10005) success10005++;

        if (t < 10)
            printf("Trial %3d: wt(N) = %d\n", t + 1, nw);
    }

    printf("\n--- Results ---\n");
    printf("Trials: %d\n", trials);
    printf("Average wt(N): %.2f\n",
           (double)total / trials);
    printf("Minimum: %d\n", minimum);
    printf("Maximum: %d\n", maximum);
    printf("wt(N) <= 5800: %d/%d\n",
           success5800, trials);
    printf("wt(N) <= 10005: %d/%d\n",
           success10005, trials);

    return 0;
}
