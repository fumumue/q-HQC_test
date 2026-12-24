#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

/* =========================================================
 * パラメータ定義（1.3n 圧縮版: T_RS = 3000, NUM_SYND = 6000）
 * ========================================================= */
#define P_MOD       20023           /* 素数 p */
#define N_DEG       20023           /* 巡回畳み込みの次数 N */
#define CODE_LEN    20022           /* F_p^* の位数 = p - 1 */
#define ALPHA       5               /* F_p^* の元 */

#define T_RS        3000            /* 最大訂正重み */
#define NUM_SYND    (2 * T_RS)      /* シンドローム長 = 6000 (約 0.3n) */
#define MAX_PRINT_ROWS 3000         /* 2列比較の表示上限行数 */

/* =========================================================
 * 素体 F_p 上の演算
 * ========================================================= */
static inline int64_t mod_p(int64_t a) {
    int64_t r = a % P_MOD;
    return (r < 0) ? (r + P_MOD) : r;
}

static int64_t mod_pow(int64_t base, int64_t exp) {
    int64_t res = 1;
    base = mod_p(base);
    while (exp > 0) {
        if (exp & 1) res = (res * base) % P_MOD;
        base = (base * base) % P_MOD;
        exp >>= 1;
    }
    return res;
}

static int64_t mod_inv(int64_t a) {
    int64_t t = 0, new_t = 1;
    int64_t r = P_MOD, new_r = mod_p(a);
    while (new_r != 0) {
        int64_t q = r / new_r;
        int64_t tmp_t = t - q * new_t;
        t = new_t; new_t = tmp_t;
        int64_t tmp_r = r - q * new_r;
        r = new_r; new_r = tmp_r;
    }
    if (r > 1) return -1;
    return mod_p(t);
}

/* =========================================================
 * 1. 巡回畳み込み積: c = a * b mod (X^N_DEG - 1, P_MOD)
 * ========================================================= */
static void poly_mul_cyclic(const int32_t *a, const int32_t *b, int32_t *c) {
    memset(c, 0, sizeof(int32_t) * N_DEG);
    for (int i = 0; i < N_DEG; i++) {
        if (a[i] == 0) continue;
        int64_t ai = a[i];
        for (int j = 0; j < N_DEG; j++) {
            if (b[j] == 0) continue;
            int idx = i + j;
            if (idx >= N_DEG) idx -= N_DEG;
            int64_t val = c[idx] + ai * b[j];
            c[idx] = (int32_t)(val % P_MOD);
        }
    }
}

static void poly_add(const int32_t *a, const int32_t *b, int32_t *out) {
    for (int i = 0; i < N_DEG; i++) {
        int64_t v = (int64_t)a[i] + b[i];
        if (v >= P_MOD) v -= P_MOD;
        out[i] = (int32_t)v;
    }
}

/* =========================================================
 * 2. 14ビット平文 <-> スパースベクトル変換
 * ========================================================= */
static void msg14_to_vec(uint16_t msg14, int32_t *vec) {
    memset(vec, 0, sizeof(int32_t) * N_DEG);
    for (int b = 0; b < 14; b++) {
        if ((msg14 >> b) & 1) {
            vec[b] = 1;
        }
    }
}

static uint16_t vec_to_msg14(const int32_t *vec) {
    uint16_t msg14 = 0;
    for (int b = 0; b < 14; b++) {
        if (vec[b] != 0) {
            msg14 |= (uint16_t)(1U << b);
        }
    }
    return msg14;
}

/* =========================================================
 * 3. RS検査行列 H によるシンドローム計算（スパース高速化版）
 * ========================================================= */
static void compute_syndrome(const int32_t *vec, int32_t *synd) {
    memset(synd, 0, sizeof(int32_t) * NUM_SYND);

    int32_t *cur = malloc(sizeof(int32_t) * CODE_LEN);
    int32_t *step = malloc(sizeof(int32_t) * CODE_LEN);
    if (!cur || !step) {
        free(cur); free(step);
        return;
    }

    int nz_cnt = 0;
    for (int j = 0; j < CODE_LEN; j++) {
        if (vec[j] != 0) {
            int64_t r = mod_pow(ALPHA, j);
            step[nz_cnt] = (int32_t)r;
            cur[nz_cnt] = (int32_t)(((int64_t)vec[j] * r) % P_MOD);
            nz_cnt++;
        }
    }

    for (int k = 0; k < NUM_SYND; k++) {
        int64_t sum = 0;
        for (int i = 0; i < nz_cnt; i++) {
            sum += cur[i];
            cur[i] = (int32_t)(((int64_t)cur[i] * step[i]) % P_MOD);
        }
        synd[k] = (int32_t)(sum % P_MOD);
    }

    free(cur);
    free(step);
}

/* =========================================================
 * 4. バーレカンプ・マッシー法 (BM法) + Chien探索 + Forney
 * ========================================================= */
static int berlekamp_massey_decode(const int32_t *synd, int32_t *out_vec) {
    memset(out_vec, 0, sizeof(int32_t) * N_DEG);

    int32_t *C = calloc(NUM_SYND + 1, sizeof(int32_t));
    int32_t *B = calloc(NUM_SYND + 1, sizeof(int32_t));
    int32_t *T = calloc(NUM_SYND + 1, sizeof(int32_t));
    int32_t *Omega = calloc(NUM_SYND, sizeof(int32_t));
    int32_t *C_deriv = calloc(NUM_SYND, sizeof(int32_t));

    if (!C || !B || !T || !Omega || !C_deriv) {
        free(C); free(B); free(T); free(Omega); free(C_deriv);
        return -1;
    }

    C[0] = 1;
    B[0] = 1;
    int L = 0, m = 1;
    int64_t b = 1;

    for (int n = 0; n < NUM_SYND; n++) {
        int64_t d = synd[n];
        for (int i = 1; i <= L; i++) {
            d += (int64_t)C[i] * synd[n - i];
            if ((i & 7) == 0) d %= P_MOD;
        }
        d %= P_MOD;

        if (d == 0) {
            m++;
        } else {
            memcpy(T, C, sizeof(int32_t) * (NUM_SYND + 1));
            int64_t inv_b = mod_inv(b);
            if (inv_b < 0) {
                free(C); free(B); free(T); free(Omega); free(C_deriv);
                return -1;
            }
            int64_t coef = (d * inv_b) % P_MOD;
            for (int i = 0; i <= NUM_SYND - m; i++) {
                if (B[i] != 0) {
                    int64_t val = C[i + m] - coef * B[i];
                    C[i + m] = (int32_t)mod_p(val);
                }
            }
            if (2 * L <= n) {
                L = n + 1 - L;
                memcpy(B, T, sizeof(int32_t) * (NUM_SYND + 1));
                b = d;
                m = 1;
            } else {
                m++;
            }
        }
    }

    if (L > T_RS) {
        free(C); free(B); free(T); free(Omega); free(C_deriv);
        return -1;
    }
    if (L == 0) {
        free(C); free(B); free(T); free(Omega); free(C_deriv);
        return 0;
    }

    for (int i = 0; i < NUM_SYND; i++) {
        int64_t sum = 0;
        int limit = (L < i) ? L : i;
        for (int j = 0; j <= limit; j++) {
            sum += (int64_t)C[j] * synd[i - j];
            if ((j & 7) == 0) sum %= P_MOD;
        }
        Omega[i] = (int32_t)(sum % P_MOD);
    }

    for (int i = 1; i <= L; i++) {
        C_deriv[i - 1] = (int32_t)(((int64_t)i * C[i]) % P_MOD);
    }

    int found = 0;
    int64_t alpha_inv = mod_inv(ALPHA);
    int64_t X_inv = 1;

    for (int j = 0; j < CODE_LEN; j++) {
        int64_t eval = 0, pow_x = 1;
        for (int i = 0; i <= L; i++) {
            eval += (int64_t)C[i] * pow_x;
            pow_x = (pow_x * X_inv) % P_MOD;
            if ((i & 7) == 0) eval %= P_MOD;
        }
        eval %= P_MOD;

        if (eval == 0) {
            int64_t om_val = 0; pow_x = 1;
            for (int i = 0; i < NUM_SYND; i++) {
                om_val += (int64_t)Omega[i] * pow_x;
                pow_x = (pow_x * X_inv) % P_MOD;
                if ((i & 7) == 0) om_val %= P_MOD;
            }
            om_val %= P_MOD;

            int64_t der_val = 0; pow_x = 1;
            for (int i = 0; i < L; i++) {
                der_val += (int64_t)C_deriv[i] * pow_x;
                pow_x = (pow_x * X_inv) % P_MOD;
                if ((i & 7) == 0) der_val %= P_MOD;
            }
            der_val %= P_MOD;

            int64_t inv_der = mod_inv(der_val);
            if (der_val == 0 || inv_der < 0) {
                free(C); free(B); free(T); free(Omega); free(C_deriv);
                return -1;
            }
            out_vec[j] = (int32_t)mod_p(-om_val * inv_der);
            found++;
        }
        X_inv = (X_inv * alpha_inv) % P_MOD;
    }

    free(C); free(B); free(T); free(Omega); free(C_deriv);
    return (found == L) ? found : -1;
}

/* =========================================================
 * 5. 多項式の剰余: rem = a % b (F_p[X] 上の除算)
 * ========================================================= */
static int poly_deg(const int32_t *a) {
    for (int i = N_DEG - 1; i >= 0; i--) {
        if (a[i] != 0) return i;
    }
    return -1;
}

static void poly_mod(const int32_t *a, const int32_t *b, int32_t *rem) {
    memcpy(rem, a, sizeof(int32_t) * N_DEG);
    int deg_b = poly_deg(b);
    if (deg_b < 0) return;

    int64_t inv_lc = mod_inv(b[deg_b]);
    for (int deg_a = poly_deg(rem); deg_a >= deg_b; deg_a--) {
        if (rem[deg_a] == 0) continue;
        int64_t factor = (rem[deg_a] * inv_lc) % P_MOD;
        int shift = deg_a - deg_b;
        for (int i = 0; i <= deg_b; i++) {
            int64_t val = rem[i + shift] - factor * b[i];
            rem[i + shift] = (int32_t)mod_p(val);
        }
    }
}

/* =========================================================
 * 6. ランダムなスパースベクトル生成
 * ========================================================= */
static void gen_sparse_vec(int32_t *vec, int weight, int max_pos) {
    memset(vec, 0, sizeof(int32_t) * N_DEG);
    int count = 0;
    while (count < weight) {
        int pos = rand() % max_pos;
        if (vec[pos] == 0) {
            vec[pos] = 1 + (rand() % (P_MOD - 1));
            count++;
        }
    }
}

/* =========================================================
 * 7. m_vec と m_final の非ゼロ成分を2列縦方向で比較表示
 * ========================================================= */
static void print_vec_compare_2col(const int32_t *m_vec,
                                   const int32_t *m_final,
                                   int n_deg,
                                   int max_rows) {
    int nz_match = 0;
    int nz_mismatch = 0;
    int nz_m_vec = 0;
    int nz_m_final = 0;
    int exact_all = 1;

    for (int i = 0; i < n_deg; i++) {
        int a = m_vec[i];
        int b = m_final[i];
        if (a != 0) nz_m_vec++;
        if (b != 0) nz_m_final++;
        if (a != b) exact_all = 0;

        if (a != 0 || b != 0) {
            if (a == b) nz_match++;
            else nz_mismatch++;
        }
    }

    printf("\n--- ベクトル比較サマリー (N=%d) ---\n", n_deg);
    printf("非ゼロ数: m_vec=%d, m_final=%d\n", nz_m_vec, nz_m_final);
    printf("非ゼロ位置の一致数: %d / 不一致数: %d / 全成分完全一致: %s\n",
           nz_match, nz_mismatch, exact_all ? "YES" : "NO");

    printf("\n%-26s | %-26s | %s\n",
           "m_vec [idx: val]", "m_final [idx: val]", "状態");
    printf("---------------------------+---------------------------+--------\n");

    int i = 0;
    int rows = 0;
    while (i < n_deg && rows < max_rows) {
        while (i < n_deg && m_vec[i] == 0 && m_final[i] == 0) {
            i++;
        }
        if (i >= n_deg) break;

        char left[32] = "";
        char right[32] = "";
        snprintf(left, sizeof(left), "[%5d: %6d]", i, m_vec[i]);
        snprintf(right, sizeof(right), "[%5d: %6d]", i, m_final[i]);
        const char *status = (m_vec[i] == m_final[i]) ? "OK" : "DIFF";

        printf("%-26s | %-26s | %s\n", left, right, status);
        rows++;
        i++;
    }

    if (i < n_deg) {
        printf("... (表示上限 %d 行で打ち切り)\n", max_rows);
    }
}

/* =========================================================
 * メイン: コマンドラインで試行回数を指定
 *   使い方: ./rs_ntru_2pass_full [試行回数]
 * ========================================================= */
int main(int argc, char **argv) {
    int trials = 1;
    if (argc >= 2) {
        trials = atoi(argv[1]);
        if (trials <= 0) trials = 1;
    }

    srand((unsigned int)time(NULL));

    printf("=== RS-NTRU 1.3n圧縮版・2回BM復号 完全版 ===\n");
    printf("パラメータ: p=%d, N=%d, CODE_LEN=%d, T_RS=%d, NUM_SYND=%d\n",
           P_MOD, N_DEG, CODE_LEN, T_RS, NUM_SYND);
    printf("暗号文サイズ: (Hv=%d, u=%d) -> 約 %.2fn\n",
           NUM_SYND, N_DEG, (double)(NUM_SYND + N_DEG) / N_DEG);
    printf("試行回数: %d\n\n", trials);

    int32_t *m_vec   = calloc(N_DEG, sizeof(int32_t));
    int32_t *x_key   = calloc(N_DEG, sizeof(int32_t));
    int32_t *y_key   = calloc(N_DEG, sizeof(int32_t));
    int32_t *h_pub   = calloc(N_DEG, sizeof(int32_t));
    int32_t *s_pub   = calloc(N_DEG, sizeof(int32_t));
    int32_t *r1      = calloc(N_DEG, sizeof(int32_t));
    int32_t *r2      = calloc(N_DEG, sizeof(int32_t));
    int32_t *u_ct    = calloc(N_DEG, sizeof(int32_t));
    int32_t *tmp1    = calloc(N_DEG, sizeof(int32_t));
    int32_t *uy_vec  = calloc(N_DEG, sizeof(int32_t));
    int32_t *z_rec   = calloc(N_DEG, sizeof(int32_t));
    int32_t *z_mod_y = calloc(N_DEG, sizeof(int32_t));
    int32_t *m_step1 = calloc(N_DEG, sizeof(int32_t));
    int32_t *m_final = calloc(N_DEG, sizeof(int32_t));

    int32_t *f_synd   = calloc(NUM_SYND, sizeof(int32_t));
    int32_t *sr2_synd = calloc(NUM_SYND, sizeof(int32_t));
    int32_t *v_ct     = calloc(NUM_SYND, sizeof(int32_t));
    int32_t *uy_synd  = calloc(NUM_SYND, sizeof(int32_t));
    int32_t *S1_synd  = calloc(NUM_SYND, sizeof(int32_t));
    int32_t *S2_synd  = calloc(NUM_SYND, sizeof(int32_t));

    if (!m_vec || !x_key || !y_key || !h_pub || !s_pub || !r1 || !r2 ||
        !u_ct || !tmp1 || !uy_vec || !z_rec || !z_mod_y || !m_step1 || !m_final ||
        !f_synd || !sr2_synd || !v_ct || !uy_synd || !S1_synd || !S2_synd) {
        fprintf(stderr, "メモリ確保に失敗しました\n");
        return 1;
    }

    int success_count = 0;
    clock_t start_all = clock();

    for (int t = 1; t <= trials; t++) {
        clock_t t0 = clock();

        /* 第1段: 14ビット平文 -> m_vec -> f_synd = H(m_vec) */
        uint16_t plain14 = (uint16_t)(rand() & 0x3FFF);
        msg14_to_vec(plain14, m_vec);
        compute_syndrome(m_vec, f_synd);

        /* 鍵生成: s = x + h*y */
        memset(x_key, 0, sizeof(int32_t) * N_DEG);
        memset(y_key, 0, sizeof(int32_t) * N_DEG);
        x_key[15] = 1; x_key[0] = 1 + (rand() % (P_MOD - 1));
        y_key[25] = 1; y_key[1] = 1 + (rand() % (P_MOD - 1));
        gen_sparse_vec(h_pub, 2, 500);

        poly_mul_cyclic(h_pub, y_key, tmp1);
        poly_add(x_key, tmp1, s_pub);

        /* 暗号化: u = r1 + h*r2, v_ct = H(s*r2) + f_synd */
        gen_sparse_vec(r1, 2, 50);
        gen_sparse_vec(r2, 2, 8);

        poly_mul_cyclic(h_pub, r2, tmp1);
        poly_add(r1, tmp1, u_ct);

        poly_mul_cyclic(s_pub, r2, tmp1);
        compute_syndrome(tmp1, sr2_synd);
        for (int k = 0; k < NUM_SYND; k++) {
            v_ct[k] = (int32_t)mod_p((int64_t)sr2_synd[k] + f_synd[k]);
        }

        /* 復号 第1回BM法: S1 = v_ct - H(u * y) */
        poly_mul_cyclic(u_ct, y_key, uy_vec);
        compute_syndrome(uy_vec, uy_synd);
        for (int k = 0; k < NUM_SYND; k++) {
            S1_synd[k] = (int32_t)mod_p((int64_t)v_ct[k] - uy_synd[k]);
        }
        int wt1 = berlekamp_massey_decode(S1_synd, z_rec);

        /* 多項式剰余: (z_rec % y) % x */
        poly_mod(z_rec, y_key, z_mod_y);
        poly_mod(z_mod_y, x_key, m_step1);

        /* 復号 第2回BM法: m_step1 -> S2 -> m_final */
        compute_syndrome(m_step1, S2_synd);
        int wt2 = berlekamp_massey_decode(S2_synd, m_final);

        uint16_t rec14 = vec_to_msg14(m_final);
        int vec_eq = (memcmp(m_vec, m_final, sizeof(int32_t) * N_DEG) == 0);
        int ok = (wt1 >= 0 && wt2 >= 0 && vec_eq && rec14 == plain14);
        if (ok) success_count++;

        double elapsed = (double)(clock() - t0) / CLOCKS_PER_SEC;
        printf("[Trial %3d] plain=0x%04X rec=0x%04X | wt1=%d wt2=%d | %s (%.3fs)\n",
               t, plain14, rec14, wt1, wt2, ok ? "OK" : "FAIL", elapsed);

        print_vec_compare_2col(m_vec, m_final, N_DEG, MAX_PRINT_ROWS);
    }

    double total_time = (double)(clock() - start_all) / CLOCKS_PER_SEC;
    printf("\n=== 結果サマリー ===\n");
    printf("成功: %d / %d (%.1f%%)\n",
           success_count, trials, (100.0 * success_count) / trials);
    printf("合計時間: %.3fs (平均 %.3fs / trial)\n",
           total_time, total_time / trials);

    free(m_vec); free(x_key); free(y_key); free(h_pub); free(s_pub);
    free(r1); free(r2); free(u_ct); free(tmp1); free(uy_vec);
    free(z_rec); free(z_mod_y); free(m_step1); free(m_final);
    free(f_synd); free(sr2_synd); free(v_ct); free(uy_synd);
    free(S1_synd); free(S2_synd);
    return 0;
}