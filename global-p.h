#include <stdio.h>
#include <stdlib.h>
#include <string.h>

//符号のパラーメータの指定。通常[N,K,T]として、
//Nは符号の長さ、Kが符号の次元、Tは訂正エラー数
//を表す。ここではDは符号長にしている。
#define N 20023 //4951 //1187,1129,887 set small prime
#define M N // order of group
#define K (1255) // degree of polynomial.  K >= 2*(NH+PT_LEN)+1 = 2*(563+64)+1 (NH=563, 平文64バイト)
#define E (15)   // bit size of prime
#define DEG N // set (K * E) < N
#define T (K / 2) // weight of error vector
#define MOD 4099 // prime modulus for polynomial coefficients

#define PRIME UINT64_C(18446744073709551557)
#define INV5  UINT64_C(7378697629483820623)


/* ---- 誤り数の設定 ----
 * 誤り数は「疎多項式の重み」で決まります。
 *   wt(err) <= WX*WR2 + WR1*WY + WE   (x*r2 - r1*y + e の重み上限)
 * これが T を超えると bm_itr が復号できません(T は global-p.h、通常 K/2)。
 * 誤りを増やしたいときは K を増やして T=K/2 を大きくし、
 * かつ下の重みを T 以下になるように設定してください。
 *
 * NERR > 0 のときは HQC 構造を使わず、ちょうど NERR 個の
 * ランダムな誤りを直接注入してデコーダ単体を試します(NERR <= T)。
 */
#define WX 120
#define WY 120
#define WR1 120
#define WR2 120
#define WE 120
#define NERR 80


/* mat / ma は K*E 列の巨大配列 (K=1255 だと各 約750MB)。
 * yami256.c (fujiyama_pke4 系) は使わないので、-DPKE_NO_MAT でコンパイルすると確保しない。 */
#ifndef PKE_NO_MAT
unsigned short mat[N][K*E] = {0};
unsigned short ma[N][K*E] = {0};
#endif
