/* Erdos #1103: exact greedy sequence with squarefree sums.
 * a_1 = 1; a_{k+1} = least x > a_k such that 2x and x + a_i (i <= k) are all squarefree.
 * Pure integer arithmetic (bit sieve of non-squarefree numbers up to 2*LIMIT+2).
 * Usage: ./greedy LIMIT > out.txt     (prints "k a_k" for all a_k <= LIMIT) */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
static uint8_t *nsf; /* bit i set <=> i is NOT squarefree */
#define NSF(i) ((nsf[(i) >> 3] >> ((i) & 7)) & 1)
int main(int argc, char **argv) {
  if (argc < 2) { fprintf(stderr, "usage: greedy LIMIT\n"); return 1; }
  uint64_t L = strtoull(argv[1], 0, 10), S = 2 * L + 2, r = 1;
  nsf = calloc(S / 8 + 1, 1);
  while ((r + 1) * (r + 1) <= S) r++;
  uint8_t *comp = calloc(r + 1, 1);
  for (uint64_t p = 2; p <= r; p++) {
    if (comp[p]) continue;
    for (uint64_t q = p * p; q <= r; q += p) comp[q] = 1;
    for (uint64_t m = p * p; m < S; m += p * p) nsf[m >> 3] |= (uint8_t)(1u << (m & 7));
  }
  uint64_t *A = malloc(sizeof(uint64_t) * 4000000);
  int k = 0;
  A[k++] = 1;
  printf("1 1\n");
  for (uint64_t x = 2; x <= L; x++) {
    if (NSF(2 * x)) continue;
    int ok = 1;
    for (int i = k - 1; i >= 0; i--) if (NSF(x + A[i])) { ok = 0; break; }
    if (ok) { A[k++] = x; printf("%d %llu\n", k, (unsigned long long)x); }
  }
  fprintf(stderr, "searched x <= %llu; found k = %d terms\n", (unsigned long long)L, k);
  return 0;
}
