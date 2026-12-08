/* Erdos #1103: exact maximal gap of the small-prime sieve set of a prefix A (Jacobsthal-type test).
 * S_z(A) = { x : x == a_1 (mod 4) and, for each odd prime p <= z, x mod p^2 not in {0} U {-a mod p^2 : a in A} }.
 * S_z(A) is periodic with period W = 4 * prod_{odd p<=z} p^2.  Prints W, #S_z(A) in one period,
 * the maximal (cyclic) gap G between consecutive elements, and G * #S / W (gap times density).
 * Integer arithmetic only.  Usage: ./smallprime_gap FILE K Z   (first K lines "k a_k" of FILE). */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc, char **argv) {
  if (argc < 4) return 1;
  FILE *f = fopen(argv[1], "r"); int K = atoi(argv[2]), z = atoi(argv[3]);
  uint64_t *A = malloc(8 * (size_t)K); int n = 0, kk; unsigned long long a;
  while (n < K && fscanf(f, "%d %llu", &kk, &a) == 2) A[n++] = a;
  int ps[32], np = 0;
  for (int p = 3; p <= z; p++) { int pr = 1; for (int d = 2; d * d <= p; d++) if (p % d == 0) pr = 0; if (pr) ps[np++] = p; }
  uint64_t W = 4; for (int i = 0; i < np; i++) W *= (uint64_t)ps[i] * ps[i];
  uint8_t *bad[32];
  for (int i = 0; i < np; i++) { uint64_t m = (uint64_t)ps[i] * ps[i]; bad[i] = calloc(m, 1); bad[i][0] = 1;
    for (int j = 0; j < n; j++) bad[i][(m - A[j] % m) % m] = 1; }
  uint64_t r[32], x0 = A[0] % 4, cnt = 0, first = 0, last = 0, G = 0; int seen = 0;
  for (int i = 0; i < np; i++) r[i] = x0 % ((uint64_t)ps[i] * ps[i]);
  for (uint64_t x = x0; x < W; x += 4) {
    int ok = 1; for (int i = 0; i < np && ok; i++) if (bad[i][r[i]]) ok = 0;
    if (ok) { if (!seen) { first = x; seen = 1; } else if (x - last > G) G = x - last; last = x; cnt++; }
    for (int i = 0; i < np; i++) { uint64_t m = (uint64_t)ps[i] * ps[i]; r[i] += 4; if (r[i] >= m) r[i] -= m; }
  }
  if (W - last + first > G) G = W - last + first;
  printf("K=%d z=%d W=%llu count=%llu maxgap=%llu W/count=%.2f maxgap*count/W=%.3f\n", n, z,
         (unsigned long long)W, (unsigned long long)cnt, (unsigned long long)G, (double)W / cnt, (double)G * cnt / W);
  return 0;
}
