# Erdős 1005: exact finite Farey test (Lean 4.36.0)

The executable farey n enumerator independently constructs all pairs
(a,d) with 0 <= a <= d <= n, d > 0 and gcd(a,d)=1.
mem_farey_iff is Lean-certified and specifies this exact membership.

fracLT compares fractions by cross multiplication; discordant
checks the reversed numerator/denominator order under x<y; between
counts intervening fractions. fareyMinimum scans every pair and
takes the minimum. Initialized xs.length is a sentinel; the finite
certificates are orders n>=4, each with a discordant pair.

Theorems farey_four_exact through farey_twelve_exact check the
independently computed fareyMinimum n = expected n with kernel
decide, not native_decide, no custom axioms, and #print axioms.

The complete formula for all n >= 4 is NOT certified here.
Additional obligations: all-n number theory and formal
connection to Mathlib Erdos1005.f using rational ncard.
List uniqueness is now proved for every n by farey_nodup,
using explicit no-duplicate filtered blocks and distinct denominators.

Run:
  ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean -DwarningAsError=true research/erdos-triple/ErdosTripleCore.lean


## Stronger universal structural certificate

farey_nodup proves that (farey n).Nodup for every n, not just
the nine finite sample orders. Combined with mem_farey_iff,
the list contains each permitted reduced pair exactly once.
Therefore between really counts distinct reduced pairs.
The remaining original-statement bridge is the canonical rational
representation and its Set.ncard, not a list multiplicity concern.
