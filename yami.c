
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>

/* 初期パラメータ：後から変更可能 */
#define DEFAULT_P       20023
#define DEFAULT_DEG_U   300
#define DEFAULT_TRIALS  100

static uint32_t mod_rand(uint32_t p)
{
    return (uint32_t)((uint64_t)rand() % p);
}

int main(int argc, char **argv)
{
    uint32_t p = DEFAULT_P;
    int deg_u = DEFAULT_DEG_U;
    int trials = DEFAULT_TRIALS;

    if (argc > 1) p = (uint32_t)strtoul(argv[1], NULL, 10);
    if (argc > 2) deg_u = atoi(argv[2]);
    if (argc > 3) trials = atoi(argv[3]);

    if (p < 2 || deg_u < 1 || trials < 1) {
        fprintf(stderr, "Invalid parameters\n");
        return 1;
    }

    srand((unsigned)time(NULL));

    uint32_t *w = calloc((size_t)deg_u, sizeof(uint32_t));
    if (!w) return 1;

    printf("Field: F_%u\n", p);
    printf("deg(u): %d\n", deg_u);
    printf("deg(w) < %d\n", deg_u);
    printf("Trials: %d\n\n", trials);

    for (int n = 0; n < trials; n++) {
        int degree = -1;

        /* ランダム多項式 w */
        for (int i = 0; i < deg_u; i++)
            w[i] = mod_rand(p);

        /* 最高次係数が0でないことを保証 */
        for (int i = deg_u - 1; i >= 0; i--) {
            if (w[i] != 0) {
                degree = i;
                break;
            }
        }

        if (degree < 0) {
            w[0] = 1;
            degree = 0;
        }

        printf("Trial %d: deg(w)=%d\n", n + 1, degree);

        for (int i = 0; i <= degree; i++)
            printf("%u%c", w[i], i == degree ? '\n' : ' ');

    }

    free(w);
    return 0;
}
