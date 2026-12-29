#include <stdio.h>
#include <stdlib.h>
#include <string.h>

//符号のパラーメータの指定。通常[N,K,T]として、
//Nは符号の長さ、Kが符号の次元、Tは訂正エラー数
//を表す。ここではDは符号長にしている。
#ifndef N
#define N 20023
#endif
#ifndef M
#define M N
#endif
#ifndef K
#define K 512
#endif
#ifndef E
#define E 15
#endif
#ifndef DEG
#define DEG N
#endif
#ifndef T
#define T (K / 2)
#endif


unsigned short mat[N][K*E] = {0};
unsigned short ma[N][K*E] = {0};
