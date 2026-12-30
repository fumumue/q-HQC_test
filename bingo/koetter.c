/*
 * koetter.c — Koetter's interpolation algorithm for Guruswami-Sudan list
 * decoding (k=2 case: weighted degree (1, k-1)=(1,1)).
 *
 * Maintains l+1 module generators G_0..G_l (each a bivariate polynomial,
 * Y-degree <= l), processes points one at a time, each with s(s+1)/2 Hasse
 * derivative conditions, updating the basis incrementally. This replaces
 * the O(unknowns^3) Gaussian elimination in gs_rs.c with an O(n*s^2*l^2)
 * algorithm, making much larger n tractable.
 */
#include <math.h>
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
}

#define KDIM 2
#define MAXL 120   /* max Y-degree we support */
#define MAXDEG 500 /* max X-degree we support */

/* generator b: flat array, coef[b2][a] = coefficient of X^a Y^b2, at index
 * b2*(MAXDEG+1)+a */
static gf *Gcoef[MAXL + 1];

static void alloc_generators(int l) {
  for (int b = 0; b <= l; b++) {
    Gcoef[b] = calloc((size_t)(l + 1) * (MAXDEG + 1), sizeof(gf));
  }
}
static void free_generators(int l) {
  for (int b = 0; b <= l; b++) {
    free(Gcoef[b]);
    Gcoef[b] = NULL;
  }
}
#define G(b, b2, a) Gcoef[b][(b2) * (MAXDEG + 1) + (a)]

static int curdeg[MAXL + 1]; /* current max X-degree actually present in
                                generator b (across all Y-powers) */

static int wdeg(int b, int l) {
  int best = -1;
  int lim = curdeg[b];
  for (int b2 = 0; b2 <= l; b2++)
    for (int a = 0; a <= lim; a++)
      if (G(b, b2, a)) {
        int w = a + (KDIM - 1) * b2;
        if (w > best)
          best = w;
      }
  return best;
}

/* Delta = Hasse_{alpha,beta} G_b evaluated at (xi,yi) */
static gf discrepancy(int b, int l, int alpha, int beta, gf xi, gf *xipow,
                      gf yi) {
  gf acc = 0;
  int lim = curdeg[b];
  for (int b2 = beta; b2 <= l; b2++) {
    if (!binom_mod2(b2, beta))
      continue;
    gf inner = 0;
    for (int a = alpha; a <= lim; a++) {
      if (!G(b, b2, a))
        continue;
      if (!binom_mod2(a, alpha))
        continue;
      inner ^= gf_mul(G(b, b2, a), xipow[a - alpha]);
    }
    if (!inner)
      continue;
    gf term = gf_mul(inner, gf_pow(yi, b2 - beta));
    acc ^= term;
  }
  return acc;
}

/* run Koetter's algorithm; returns l actually used, fills Gcoef[0..l] */
int koetter_interpolate(int n, gf *Xp, gf *Yp, int D, int s, int *Lout) {
  int l = 0;
  while ((D - (KDIM - 1) * (l + 1)) >= 0)
    l++;
  if (l > MAXL)
    l = MAXL;
  *Lout = l;
  alloc_generators(l);
  for (int b = 0; b <= l; b++) {
    G(b, b, 0) = 1;
    curdeg[b] = 0;
  } /* G_b(X,Y)=Y^b */

  gf xipow[MAXDEG + 1];
  for (int i = 0; i < n; i++) {
    gf xi = Xp[i], yi = Yp[i];
    xipow[0] = 1;
    for (int a = 1; a <= MAXDEG; a++)
      xipow[a] = gf_mul(xipow[a - 1], xi);
    for (int mu = 0; mu < s; mu++) {
      for (int nu = 0; nu <= mu; nu++) {
        int alpha = mu - nu, beta = nu;
        gf delta[MAXL + 1];
        int bstar = -1, bestw = 0;
        for (int b = 0; b <= l; b++) {
          delta[b] = discrepancy(b, l, alpha, beta, xi, xipow, yi);
          if (delta[b]) {
            int w = wdeg(b, l);
            if (bstar < 0 || w < bestw) {
              bstar = b;
              bestw = w;
            }
          }
        }
        if (bstar < 0)
          continue; /* already satisfied */
        gf dstar = delta[bstar];
        for (int b = 0; b <= l; b++) {
          if (b == bstar || !delta[b])
            continue;
          gf db = delta[b];
          int lim = curdeg[b] > curdeg[bstar] ? curdeg[b] : curdeg[bstar];
          /* G_b := dstar*G_b + db*G_bstar  (char2: + = xor) */
          for (int b2 = 0; b2 <= l; b2++)
            for (int a = 0; a <= lim; a++) {
              gf nv = gf_mul(dstar, G(b, b2, a)) ^ gf_mul(db, G(bstar, b2, a));
              G(b, b2, a) = nv;
            }
          if (lim > curdeg[b])
            curdeg[b] = lim;
        }
        /* G_bstar := (X - xi)*G_bstar = X*G_bstar + xi*G_bstar (char2) */
        {
          int newlim = curdeg[bstar] + 1;
          if (newlim > MAXDEG)
            newlim = MAXDEG;
          for (int b2 = 0; b2 <= l; b2++) {
            for (int a = newlim; a >= 1; a--)
              G(bstar, b2, a) =
                  G(bstar, b2, a - 1) ^ gf_mul(xi, G(bstar, b2, a));
            G(bstar, b2, 0) = gf_mul(xi, G(bstar, b2, 0));
          }
          curdeg[bstar] = newlim;
        }
      }
    }
  }
  return l;
}

/* pick the generator with minimum weighted degree; copy into Qc[a][b] layout
 * matching gs_rs.c */
gf Qc[MAXDEG + 1][MAXL + 1];
int extract_min_degree_Q(int l) {
  int best = -1, bestw = 1 << 30;
  for (int b = 0; b <= l; b++) {
    int w = wdeg(b, l);
    if (w < 0)
      continue;
    if (w < bestw) {
      bestw = w;
      best = b;
    }
  }
  memset(Qc, 0, sizeof(Qc));
  int lim = curdeg[best];
  for (int b2 = 0; b2 <= l; b2++)
    for (int a = 0; a <= lim; a++)
      Qc[a][b2] = G(best, b2, a);
  return best;
}

/* ---- root finding (same 2-level Roth-Ruckenstein as gs_rs.c) ---- */
static int find_roots(gf *coeffs, int deg, gf *roots) {
  int allzero = 1;
  for (int i = 0; i <= deg; i++)
    if (coeffs[i])
      allzero = 0;
  if (allzero)
    return -1;
  int cnt = 0;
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
int ncands;
void root_find(int L) {
  gf q0[MAXL + 1];
  for (int b = 0; b <= L; b++)
    q0[b] = Qc[0][b];
  gf f0roots[QFIELD];
  int nf0 = find_roots(q0, L, f0roots);
  if (nf0 < 0)
    return;
  for (int r0 = 0; r0 < nf0; r0++) {
    gf f0 = f0roots[r0];
    static gf R[MAXDEG + MAXL + 2][MAXL + 1];
    memset(R, 0, sizeof(R));
    int maxA = 0;
    for (int b = 0; b <= L; b++)
      for (int a = 0; a <= MAXDEG; a++) {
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
      continue;
    gf q1[MAXL + 1];
    for (int j = 0; j <= L; j++)
      q1[j] = R[m][j];
    gf f1roots[QFIELD];
    int nf1 = find_roots(q1, L, f1roots);
    if (nf1 < 0)
      continue;
    for (int r1 = 0; r1 < nf1; r1++)
      if (ncands < MAXCAND) {
        cands[ncands].f0 = f0;
        cands[ncands].f1 = f1roots[r1];
        ncands++;
      }
  }
}

int main(int argc, char **argv) {
  srand(argc > 1 ? atoi(argv[1]) : 1);
  int n = argc > 2 ? atoi(argv[2]) : 4000;
  int s = argc > 3 ? atoi(argv[3]) : 2;
  int inject_errors = argc > 4 ? atoi(argv[4]) : 1500;

  gf *X = malloc(sizeof(gf) * n), *Y = malloc(sizeof(gf) * n),
     *T = malloc(sizeof(gf) * n);
  for (int i = 0; i < n; i++)
    X[i] = (gf)i;
  gf f0_true = (gf)(rand() & MASK), f1_true = (gf)(rand() & MASK);
  for (int i = 0; i < n; i++)
    Y[i] = f0_true ^ gf_mul(f1_true, X[i]);
  memcpy(T, Y, sizeof(gf) * n);
  int *used = calloc(n, sizeof(int));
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
  int D = (int)(sqrt((double)n * (KDIM - 1) * s * (s + 1))) + 2;
  printf("n=%d s=%d injected_errors=%d D=%d\n", n, s, inject_errors, D);

  clock_t t0 = clock();
  int l;
  int l_used = koetter_interpolate(n, X, T, D, s, &l);
  int bestb = extract_min_degree_Q(l);
  clock_t t1 = clock();
  printf("Koetter interpolation done in %.3fs, l=%d, chosen generator b=%d, "
         "wdeg=%d\n",
         (double)(t1 - t0) / CLOCKS_PER_SEC, l_used, bestb, wdeg(bestb, l));

  ncands = 0;
  root_find(l);
  printf("candidates: %d\n", ncands);
  int found = 0;
  for (int c = 0; c < ncands; c++) {
    int agree = 0;
    for (int i = 0; i < n; i++)
      if ((cands[c].f0 ^ gf_mul(cands[c].f1, X[i])) == T[i])
        agree++;
    if (cands[c].f0 == f0_true && cands[c].f1 == f1_true) {
      found = 1;
      printf("  TRUE candidate found, agreement=%d/%d\n", agree, n);
    }
  }
  printf("true (f0,f1)=(%03x,%03x) found=%s, needed agreement=%d\n", f0_true,
         f1_true, found ? "YES" : "NO", n - inject_errors);
  free_generators(l);
  return 0;
}
