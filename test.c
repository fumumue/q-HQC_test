#include <stdio.h>

typedef struct {
    long long x;
    long long y;
} Point;

/* 負の数も安全に [0, p-1] に収める mod */
static long long mod_norm(long long a, long long p) {
    long long r = a % p;
    return (r < 0) ? (r + p) : r;
}

/* 拡張ユークリッド互除法で mod p の逆元を求める（gcd != 1 なら -1） */
static long long mod_inv(long long a, long long p) {
    long long t = 0, new_t = 1;
    long long r = p, new_r = mod_norm(a, p);
    while (new_r != 0) {
        long long q = r / new_r;
        long long tmp_t = t - q * new_t;
        t = new_t;
        new_t = tmp_t;
        long long tmp_r = r - q * new_r;
        r = new_r;
        new_r = tmp_r;
    }
    if (r > 1) return -1;
    return mod_norm(t, p);
}

/* coeffs[0] + coeffs[1]*x + ... + coeffs[k-1]*x^(k-1) を xs 各点で評価 */
static void encode_rs_prime(const long long *coeffs, int k,
                            const long long *xs, long long *ys, int n,
                            long long p) {
    for (int i = 0; i < n; i++) {
        long long x = mod_norm(xs[i], p);
        long long val = 0;
        long long power = 1;
        for (int j = 0; j < k; j++) {
            long long term = (mod_norm(coeffs[j], p) * power) % p;
            val = (val + term) % p;
            power = (power * x) % p;
        }
        ys[i] = val;
    }
}

/* points (k個) からラグランジュ補間で f(x_target) mod p を求める */
static long long lagrange_eval(const Point *points, int k,
                               long long x_target, long long p) {
    long long total = 0;
    long long xt = mod_norm(x_target, p);

    for (int i = 0; i < k; i++) {
        long long xi = mod_norm(points[i].x, p);
        long long yi = mod_norm(points[i].y, p);
        long long num = 1;
        long long den = 1;

        for (int j = 0; j < k; j++) {
            if (i == j) continue;
            long long xj = mod_norm(points[j].x, p);
            num = (num * mod_norm(xt - xj, p)) % p;
            den = (den * mod_norm(xi - xj, p)) % p;
        }

        long long inv_den = mod_inv(den, p);
        long long li = (num * inv_den) % p;
        total = (total + yi * li) % p;
    }
    return total;
}

int main(void) {
    long long p = 11;
    int k = 2; /* 多項式次数 k-1 = 1（直線: f(x) = 7 + 3x mod 11） */
    long long coeffs[2] = {7, 3};

    long long xs[5] = {1, 2, 3, 4, 5};
    long long ys[5] = {0};
    int n = 5;

    encode_rs_prime(coeffs, k, xs, ys, n, p);

    printf("Shares (p=%lld):\n", p);
    for (int i = 0; i < n; i++) {
        printf("  (%lld, %lld)\n", xs[i], ys[i]);
    }

    /* 5点のうち2点（xs[0]とxs[3]）だけで f(0) を復元 */
    Point subset[2] = {
        {xs[0], ys[0]},
        {xs[3], ys[3]}
    };
    long long f0 = lagrange_eval(subset, k, 0, p);
    printf("Recovered f(0) = %lld\n", f0);

    return 0;
}