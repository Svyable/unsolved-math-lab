/* Erdos #1103: exact number of legal one-point extensions in dyadic windows.
 * For a prefix A_k of the greedy sequence (file "k a_k"), counts x in (X, 2X], x not in A_k,
 * with 2x and all x + a (a in A_k) squarefree.  Integer arithmetic; OpenMP over windows.
 * Usage: ./legal_count FILE "k1,k2,..." IMIN IMAX      (X = 2^i, IMIN <= i <= IMAX)
 * Output lines: k i X count                                                       */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
static uint8_t *nsf;
#define NSF(i) ((nsf[(i) >> 3] >> ((i) & 7)) & 1)
int main(int argc, char **argv) {
  FILE *f = fopen(argv[1], "r"); uint64_t A[5000]; int n = 0, kk; unsigned long long a;
  while (fscanf(f, "%d %llu", &kk, &a) == 2 && n < 5000) A[n++] = a;
  int ks[64], nk = 0; char *tok = strtok(argv[2], ",");
  while (tok) { ks[nk++] = atoi(tok); tok = strtok(0, ","); }
  int imin = atoi(argv[3]), imax = atoi(argv[4]);
  uint64_t S = (2ull << imax) * 2 + 2 + A[n - 1] + 8, r = 1;
  nsf = calloc(S / 8 + 1, 1);
  while ((r + 1) * (r + 1) <= S) r++;
  uint8_t *comp = calloc(r + 1, 1);
  for (uint64_t p = 2; p <= r; p++) { if (comp[p]) continue;
    for (uint64_t q = p * p; q <= r; q += p) comp[q] = 1;
    for (uint64_t m = p * p; m < S; m += p * p) nsf[m >> 3] |= (uint8_t)(1u << (m & 7)); }
  for (int t = 0; t < nk; t++) {
    int k = ks[t];
    #pragma omp parallel for schedule(dynamic)
    for (int i = imin; i <= imax; i++) {
      uint64_t X = 1ull << i, cnt = 0;
      if (X <= A[k - 1]) continue;
      for (uint64_t x = X + 1; x <= 2 * X; x++) {
        if (NSF(2 * x)) continue;
        int ok = 1; for (int j = k - 1; j >= 0; j--) if (NSF(x + A[j])) { ok = 0; break; }
        cnt += ok;
      }
      #pragma omp critical
      { printf("%d %d %llu %llu\n", k, i, (unsigned long long)X, (unsigned long long)cnt); fflush(stdout); }
    }
  }
  return 0;
}
