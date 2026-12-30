#include <math.h>
/* Guruswami-Sudan list decoding for a dimension-k=2 RS/one-point code,
   general Y-degree interpolation (not restricted), with Roth-Ruckenstein-style
   2-level root finding (since deg(f)<2 means f=f0+f1*X, found in 2 steps). */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define QFIELD 4096
#define MASK 0x0fff
#define RED 0x1053
typedef uint16_t gf;

static gf gf_mul(gf a, gf b) {
  uint32_t aa = a, bb = b, r = 0;
  for (int i = 0; i < 12; i++) {
    if (bb & 1u)
      r ^= aa;
    bb >>= 1;
    aa <<= 1;
    if (aa & 0x1000u)
      aa ^= RED;
  }
  return (gf)(r & MASK);
}
static gf gf_pow(gf a, unsigned e) {
  gf r = 1;
  while (e) {
    if (e & 1u)
      r = gf_mul(r, a);
    a = gf_mul(a, a);
    e >>= 1;
  }
  return r;
}
static gf gf_inv(gf a) { return a ? gf_pow(a, 4094) : 0; }
static gf gf_div(gf a, gf b) { return gf_mul(a, gf_inv(b)); }

static int binom_mod2(int a, int b) {
  if (b < 0 || a < 0 || b > a)
    return 0;
  return ((a & b) == b) ? 1 : 0;
} /* Lucas' theorem, char 2 */

#define KDIM 2 /* k-1 = 1, weight for Y in (1,k-1)-weighted degree */
#define MAXD 150
#define MAXL 150

/* Q coefficients: Q[a][b], a=0..Da, b=0..L. We store as a flat array with bound
 * MAXD,MAXL. */
static gf Qc[MAXD + 1][MAXL + 1];
int Da_of_b(int D, int b) {
  int v = D - (KDIM - 1) * b;
  return v < 0 ? -1 : v;
} /* Da(b) = D - (k-1)*b */

/* interpolate: find nonzero Q with wdeg<=D, zero of multiplicity>=s at all n
 * points (X[i],Y[i]) */
int interpolate(int n, gf *Xp, gf *Yp, int D, int s, int *Lout) {
  int L = 0;
  while (Da_of_b(D, L + 1) >= 0)
    L++; /* max b with Da(b)>=0 */
  *Lout = L;
  /* enumerate unknown list: (a,b) pairs */
  int idx_a[8000], idx_b[8000], nunk = 0;
  for (int b = 0; b <= L; b++) {
    int Da = Da_of_b(D, b);
    for (int a = 0; a <= Da; a++) {
      idx_a[nunk] = a;
      idx_b[nunk] = b;
      nunk++;
    }
  }
  if (nunk > 7900) {
    fprintf(stderr, "too many unknowns %d\n", nunk);
    return 0;
  }
  /* build constraint rows: for each point i, each (alpha,beta) with
   * alpha+beta<s */
  int maxrows = n * s * (s + 1) / 2 + 10;
  gf **Arow = malloc(sizeof(gf *) * maxrows);
  int nrows = 0;
  for (int i = 0; i < n; i++) {
    for (int alpha = 0; alpha < s; alpha++)
      for (int beta = 0; beta < s - alpha; beta++) {
        gf *row = calloc(nunk, sizeof(gf));
        for (int u = 0; u < nunk; u++) {
          int a = idx_a[u], b = idx_b[u];
          if (a < alpha || b < beta)
            continue;
          if (!binom_mod2(a, alpha) || !binom_mod2(b, beta))
            continue;
          gf val = gf_mul(gf_pow(Xp[i], a - alpha), gf_pow(Yp[i], b - beta));
          row[u] = val;
        }
        Arow[nrows++] = row;
      }
  }
  if (nunk <= nrows) {
    for (int r = 0; r < nrows; r++)
      free(Arow[r]);
    free(Arow);
    return 0; /* not guaranteed solvable */
  }
  /* Gaussian elimination to find a nonzero vector in the null space of the
   * nrows x nunk matrix */
  int *pivcol = malloc(sizeof(int) * nrows);
  int row = 0;
  for (int col = 0; col < nunk && row < nrows; col++) {
    int piv = -1;
    for (int r = row; r < nrows; r++)
      if (Arow[r][col]) {
        piv = r;
        break;
      }
    if (piv < 0)
      continue;
    if (piv != row) {
      gf *t = Arow[row];
      Arow[row] = Arow[piv];
      Arow[piv] = t;
    }
    gf invp = gf_inv(Arow[row][col]);
    for (int c = 0; c < nunk; c++)
      Arow[row][c] = gf_mul(Arow[row][c], invp);
    for (int r = 0; r < nrows; r++) {
      if (r == row)
        continue;
      gf f = Arow[r][col];
      if (!f)
        continue;
      for (int c = 0; c < nunk; c++)
        Arow[r][c] ^= gf_mul(f, Arow[row][c]);
    }
    pivcol[row] = col;
    row++;
  }
  int rank = row;
  /* free variable = first non-pivot column */
  int is_piv[8000] = {0};
  for (int r = 0; r < rank; r++)
    is_piv[pivcol[r]] = 1;
  int freecol = -1;
  for (int c = 0; c < nunk; c++)
    if (!is_piv[c]) {
      freecol = c;
      break;
    }
  if (freecol < 0) {
    for (int r = 0; r < nrows; r++)
      free(Arow[r]);
    free(Arow);
    free(pivcol);
    return 0;
  }
  gf sol[8000];
  memset(sol, 0, sizeof(sol));
  sol[freecol] = 1;
  for (int r = 0; r < rank; r++) {
    if (Arow[r][freecol])
      sol[pivcol[r]] = Arow[r][freecol];
  }
  /* write into Qc */
  memset(Qc, 0, sizeof(Qc));
  for (int u = 0; u < nunk; u++)
    Qc[idx_a[u]][idx_b[u]] = sol[u];
  for (int r = 0; r < nrows; r++)
    free(Arow[r]);
  free(Arow);
  free(pivcol);
  return 1;
}

/* find roots of univariate poly (coeffs[0..deg]) over GF(4096) by brute force
 * evaluation */
int find_roots(gf *coeffs, int deg, gf *roots) {
  int cnt = 0;
  /* skip if identically zero */
  int allzero = 1;
  for (int i = 0; i <= deg; i++)
    if (coeffs[i])
      allzero = 0;
  if (allzero)
    return -1; /* every value is a root: ambiguous, caller should handle */
  for (int v = 0; v < QFIELD; v++) {
    gf acc = 0, p = 1;
    for (int i = 0; i <= deg; i++) {
      acc ^= gf_mul(coeffs[i], p);
      p = gf_mul(p, (gf)v);
    }
    if (acc == 0)
      roots[cnt++] = (gf)v;
  }
  return cnt;
}

typedef struct {
  gf f0, f1;
} candidate_t;
#define MAXCAND 256
candidate_t cands[MAXCAND];
int ncands = 0;

void root_find(int L) {
  /* Q0(Y) = Qc[0][0..L] */
  gf q0[MAXL + 1];
  for (int b = 0; b <= L; b++)
    q0[b] = Qc[0][b];
  gf f0roots[QFIELD];
  int nf0 = find_roots(q0, L, f0roots);
  if (nf0 < 0) {
    fprintf(stderr, "Q(0,Y) identically zero -- degenerate, skipping\n");
    return;
  }
  for (int r0 = 0; r0 < nf0; r0++) {
    gf f0 = f0roots[r0];
    /* substitute Y = f0 + X*Z into Q(X,Y) = sum q[a][b] X^a Y^b
       Y^b = sum_j C(b,j)mod2 * f0^(b-j) * X^j * Z^j
       R[a+j][j] += C(b,j)*q[a][b]*f0^(b-j)  for j<=b */
    gf R[MAXD + MAXL + 2][MAXL + 1];
    memset(R, 0, sizeof(R));
    int maxA = 0;
    for (int b = 0; b <= L; b++) {
      int Da = Da_of_b(MAXD, b);
      if (Da < 0)
        Da = -1; /* just bound scan range below using MAXD */
      for (int a = 0; a <= MAXD; a++) {
        if (!Qc[a][b])
          continue;
        for (int j = 0; j <= b; j++) {
          if (!binom_mod2(b, j))
            continue;
          gf coef = gf_mul(Qc[a][b], gf_pow(f0, b - j));
          R[a + j][j] ^= coef;
          if (a + j > maxA)
            maxA = a + j;
        }
      }
    }
    /* find smallest a' with R[a'][*] not all zero */
    int m = -1;
    for (int a = 0; a <= maxA; a++) {
      int nz = 0;
      for (int j = 0; j <= L; j++)
        if (R[a][j])
          nz = 1;
      if (nz) {
        m = a;
        break;
      }
    }
    if (m < 0)
      continue; /* R identically zero: shouldn't happen for valid Q */
    gf q1[MAXL + 1];
    for (int j = 0; j <= L; j++)
      q1[j] = R[m][j];
    gf f1roots[QFIELD];
    int nf1 = find_roots(q1, L, f1roots);
    if (nf1 < 0)
      continue;
    for (int r1 = 0; r1 < nf1; r1++) {
      if (ncands < MAXCAND) {
        cands[ncands].f0 = f0;
        cands[ncands].f1 = f1roots[r1];
        ncands++;
      }
    }
  }
}

int main(int argc, char **argv) {
  srand(argc > 1 ? atoi(argv[1]) : 1);
  int n = argc > 2 ? atoi(argv[2]) : 150;
  int s = argc > 3 ? atoi(argv[3]) : 2;
  int inject_errors =
      argc > 4 ? atoi(argv[4]) : 100; /* how many positions to corrupt */

  gf *X = malloc(sizeof(gf) * n), *Y = malloc(sizeof(gf) * n),
     *T = malloc(sizeof(gf) * n);
  for (int i = 0; i < n; i++)
    X[i] = (gf)i;
  gf f0_true = (gf)(rand() & MASK), f1_true = (gf)(rand() & MASK);
  for (int i = 0; i < n; i++)
    Y[i] = f0_true ^ gf_mul(f1_true, X[i]);
  memcpy(T, Y, sizeof(gf) * n);
  /* inject errors */
  int used[20000] = {0};
  for (int e = 0; e < inject_errors; e++) {
    int p;
    do {
      p = rand() % n;
    } while (used[p]);
    used[p] = 1;
    gf v;
    do {
      v = rand() & MASK;
    } while (v == T[p]);
    T[p] = v;
  }

  /* choose D via the formula D ~ sqrt(n*(k-1)*s*(s+1)), k-1=1 */
  int D = (int)(sqrt((double)n * 1 * s * (s + 1))) + 2;
  printf("n=%d, s=%d, injected errors=%d, chosen D=%d\n", n, s, inject_errors,
         D);

  int L;
  if (!interpolate(n, X, T, D, s, &L)) {
    printf("interpolation failed (D too small for this s): try larger D\n");
    return 1;
  }
  printf("interpolation succeeded: L(max Y-degree)=%d\n", L);

  ncands = 0;
  root_find(L);
  printf("candidates from root-finding: %d\n", ncands);

  int found_true = 0, best_agree = -1, best_count = 0;
  for (int c = 0; c < ncands; c++) {
    int agree = 0;
    for (int i = 0; i < n; i++)
      if ((cands[c].f0 ^ gf_mul(cands[c].f1, X[i])) == T[i])
        agree++;
    if (agree > best_agree) {
      best_agree = agree;
      best_count = 1;
    } else if (agree == best_agree)
      best_count++;
    if (cands[c].f0 == f0_true && cands[c].f1 == f1_true)
      found_true = 1;
    printf("  candidate (%03x,%03x) agreement=%d/%d %s\n", cands[c].f0,
           cands[c].f1, agree, n,
           (cands[c].f0 == f0_true && cands[c].f1 == f1_true) ? "<-- TRUE"
                                                              : "");
  }
  printf("\ntrue (f0,f1)=(%03x,%03x), true found in list: %s, agreement "
         "needed=%d, true agreement=%d\n",
         f0_true, f1_true, found_true ? "YES" : "NO", n - inject_errors,
         n - inject_errors);
  return 0;
}
