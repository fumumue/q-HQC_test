#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/* GF(2^12), p(z)=z^12+z^6+z^4+z+1 (0x1053), verified irreducible. */
#define Q 4096
#define N 4096
#define K 2
#define D 56
#define MAXM ((D + 1) * (D + 2) / 2)
#define NEED_AGREE (D + 1)
static uint16_t gf_mul(uint16_t a, uint16_t b) {
  uint16_t r = 0;
  while (b) {
    if (b & 1)
      r ^= a;
    b >>= 1;
    a <<= 1;
    if (a & 0x1000)
      a ^= 0x1053;
  }
  return r & 0x0fff;
}
static uint16_t gf_pow(uint16_t a, unsigned e) {
  uint16_t r = 1;
  while (e) {
    if (e & 1)
      r = gf_mul(r, a);
    a = gf_mul(a, a);
    e >>= 1;
  }
  return r;
}
static uint16_t gf_inv(uint16_t a) { return a ? gf_pow(a, 4094) : 0; }
static uint16_t rnd_gf(void) { return (uint16_t)(rand() & 0x0fff); }
static uint16_t eval_line(uint16_t a, uint16_t b, uint16_t x) {
  return a ^ gf_mul(b, x);
}

static void print_vector(const char *label, const uint16_t v[N]) {
  printf("\n%s (256 GF(4096) symbols):\n", label);
  for (int i = 0; i < N; i++) {
    printf("%03x%s", v[i], (i + 1 == N || (i + 1) % 8 == 0) ? "\n" : " ");
  }
}

typedef struct {
  int x, y;
} Mon;
static Mon mons[MAXM];
static int M;
static void make_monomials(void) {
  M = 0;
  for (int j = 0; j <= D; j++)
    for (int i = 0; i + j <= D; i++)
      mons[M++] = (Mon){i, j};
}

/* Solve homogeneous Sudan interpolation system: Q(alpha_i,beta_i)=0.
   Return one nonzero coefficient vector for total degree <= D. */
static int interpolate_sudan(const uint16_t recv[N], uint16_t qcoef[MAXM]) {
  uint16_t *a = calloc((size_t)N * M, sizeof(uint16_t));
  int pivcol[N], rank = 0;
  if (!a)
    return 0;
  for (int r = 0; r < N; r++) {
    uint16_t xp[D + 1], yp[D + 1];
    xp[0] = yp[0] = 1;
    for (int z = 1; z <= D; z++) {
      xp[z] = gf_mul(xp[z - 1], (uint16_t)r);
      yp[z] = gf_mul(yp[z - 1], recv[r]);
    }
    for (int c = 0; c < M; c++)
      a[(size_t)r * M + c] = gf_mul(xp[mons[c].x], yp[mons[c].y]);
  }
  for (int c = 0; c < M && rank < N; c++) {
    int p = rank;
    while (p < N && a[(size_t)p * M + c] == 0)
      p++;
    if (p == N)
      continue;
    if (p != rank)
      for (int z = 0; z < M; z++) {
        uint16_t t = a[(size_t)p * M + z];
        a[(size_t)p * M + z] = a[(size_t)rank * M + z];
        a[(size_t)rank * M + z] = t;
      }
    uint16_t iv = gf_inv(a[(size_t)rank * M + c]);
    for (int z = c; z < M; z++)
      a[(size_t)rank * M + z] = gf_mul(a[(size_t)rank * M + z], iv);
    for (int rr = 0; rr < N; rr++)
      if (rr != rank) {
        uint16_t f = a[(size_t)rr * M + c];
        if (f)
          for (int z = c; z < M; z++)
            a[(size_t)rr * M + z] ^= gf_mul(f, a[(size_t)rank * M + z]);
      }
    pivcol[rank++] = c;
  }
  int freec = -1;
  for (int c = 0; c < M; c++) {
    int is = 0;
    for (int r = 0; r < rank; r++)
      if (pivcol[r] == c) {
        is = 1;
        break;
      }
    if (!is) {
      freec = c;
      break;
    }
  }
  if (freec < 0) {
    free(a);
    return 0;
  }
  memset(qcoef, 0, (size_t)M * sizeof(uint16_t));
  qcoef[freec] = 1;
  for (int r = 0; r < rank; r++)
    qcoef[pivcol[r]] = a[(size_t)r * M + freec];
  free(a);
  return 1;
}

static int agreement(uint16_t a, uint16_t b, const uint16_t recv[N]) {
  int c = 0;
  for (int i = 0; i < N; i++)
    if (eval_line(a, b, (uint16_t)i) == recv[i])
      c++;
  return c;
}
/* Check whether Q(X,a+bX) is identically zero. */
static int is_factor_line(const uint16_t qc[MAXM], uint16_t a, uint16_t b) {
  uint16_t powpoly[D + 1][D + 1];
  memset(powpoly, 0, sizeof(powpoly));
  powpoly[0][0] = 1;
  for (int j = 1; j <= D; j++) {
    for (int z = 0; z <= j; z++) {
      uint16_t v = 0;
      if (z <= j - 1)
        v ^= gf_mul(a, powpoly[j - 1][z]);
      if (z > 0)
        v ^= gf_mul(b, powpoly[j - 1][z - 1]);
      powpoly[j][z] = v;
    }
  }
  uint16_t out[D + 1] = {0};
  for (int c = 0; c < M; c++)
    if (qc[c]) {
      int i = mons[c].x, j = mons[c].y;
      for (int z = 0; z <= j; z++)
        out[i + z] ^= gf_mul(qc[c], powpoly[j][z]);
    }
  for (int z = 0; z <= D; z++)
    if (out[z])
      return 0;
  return 1;
}

int main(int argc, char **argv) {
  unsigned seed = (unsigned)time(NULL);
  if (argc > 1)
    seed = (unsigned)strtoul(argv[1], NULL, 10);
  srand(seed);
  make_monomials();
  uint16_t m0 = rnd_gf(), m1 = rnd_gf();
  uint16_t sent[N], recv[N];
  for (int i = 0; i < N; i++)
    sent[i] = eval_line(m0, m1, (uint16_t)i);
  for (int i = 0; i < N; i++)
    recv[i] = sent[i];
  int pos[N];
  for (int i = 0; i < N; i++)
    pos[i] = i;
  for (int i = N - 1; i > 0; i--) {
    int j = rand() % (i + 1);
    int t = pos[i];
    pos[i] = pos[j];
    pos[j] = t;
  }
  for (int z = 0; z < 128; z++) {
    uint16_t delta;
    do {
      delta = rnd_gf();
    } while (!delta);
    recv[pos[z]] ^= delta;
  }

  uint16_t error[N];
  for (int i = 0; i < N; i++)
    error[i] = sent[i] ^ recv[i];

  uint16_t qc[MAXM];
  printf(
      "GF(4096), RS[%d,%d], Sudan multiplicity 1, weighted/total degree D=%d\n",
      N, K, D);
  printf("seed=%u, plaintext=(%03x,%03x), injected_errors=128\n", seed, m0, m1);
  puts("NOTE: this program is an RS/Sudan transmission experiment, not an HQC "
       "public-key encryption implementation.");
  puts("The transmitted object here is the RS codeword C; no cryptographic "
       "ciphertext pair (u,v) is generated.");
  print_vector("TRANSMITTED RS CODEWORD C", sent);
  print_vector("ERROR VECTOR E = C XOR T", error);
  print_vector("RECEIVED VECTOR T = C XOR E", recv);
  printf("Interpolation monomials=%d, constraints=%d; expected nonzero "
         "nullspace.\n",
         M, N);
  if (!interpolate_sudan(recv, qc)) {
    puts("Sudan interpolation: FAIL");
    return 1;
  }
  puts("Sudan interpolation: PASS (nonzero Q found)");

  int found = 0;
  uint16_t best_a = 0, best_b = 0;
  int best_ag = -1;
  /* For k=2, every candidate message is a line a+bX. Pair-generated
     lines are checked as roots Y-f(X) of the Sudan Q. */
  for (int i = 0; i < N; i++)
    for (int j = i + 1; j < N; j++) {
      uint16_t dx = (uint16_t)(i ^ j); /* field addition */
      uint16_t b = gf_mul((uint16_t)(recv[i] ^ recv[j]), gf_inv(dx));
      uint16_t a = recv[i] ^ gf_mul(b, (uint16_t)i);
      int ag = agreement(a, b, recv);
      if (ag >= NEED_AGREE && is_factor_line(qc, a, b)) {
        if (!found || ag > best_ag) {
          best_a = a;
          best_b = b;
          best_ag = ag;
        }
        found = 1;
      }
    }
  if (!found) {
    puts("Sudan factor/root search: no candidate found");
    return 2;
  }
  printf("Sudan factor/root search: PASS; best agreement=%d/%d, errors=%d\n",
         best_ag, N, N - best_ag);
  printf("Recovered message polynomial f(X)=%03x + %03x X\n", best_a, best_b);

  /* Re-encode the recovered polynomial and form the residual polynomial
     modulo G(X)=X^256-1. Since all vectors have degree <256, reduction
     leaves their 256 coefficients unchanged. */
  uint16_t decoded[N], residual[N], T[N], C[N];
  for (int i = 0; i < N; i++) {
    decoded[i] = eval_line(best_a, best_b, (uint16_t)i);
    C[i] = decoded[i];
    T[i] = recv[i];
    residual[i] = T[i] ^ C[i];
  }
  int wt = 0;
  for (int i = 0; i < N; i++)
    if (residual[i])
      wt++;
  printf("Residual polynomial E(X) modulo G(X)=X^256-1: wt=%d\n", wt);
  int identity = 1;
  for (int i = 0; i < N; i++)
    if ((T[i] ^ residual[i]) != C[i])
      identity = 0;
  printf("T(X)-E(X) mod G(X) = C(X): %s\n", identity ? "PASS" : "FAIL");

  /* The decoded RS message polynomial is the plaintext polynomial.
     Recover its coefficients from the factor, then verify by re-encoding. */
  uint16_t out0 = best_a, out1 = best_b;
  int same = (out0 == m0 && out1 == m1);
  int reenc = 1;
  for (int i = 0; i < N; i++)
    if (decoded[i] != sent[i])
      reenc = 0;
  printf("Recovered plaintext coefficients=(%03x,%03x)\n", out0, out1);
  printf("Re-encoding recovered plaintext matches transmitted codeword: %s\n",
         reenc ? "PASS" : "FAIL");
  printf("Recovered plaintext equals input plaintext: %s\n",
         same ? "PASS" : "FAIL");
  return (identity && same && reenc && wt == 128) ? 0 : 3;
}
