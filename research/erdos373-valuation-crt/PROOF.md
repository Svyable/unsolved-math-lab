# Erdős #373: the Hickerson list below 43!

**Status:** written proof with a replayable exact-integer certificate; not a Lean proof, not a claim of historical priority, and not the unrestricted classification.

**Claim.** For integers (2\le a_t\le\cdots\le a_1\le n-2) and (t\ge2), if (n<43!) and (n!=\prod_i a_i!), then the ordered data (n;(a_i)) are exactly
(9;(7,3,3,2)), (10;(7,6)), (10;(7,5,3)), and (16;(14,5,2)).
This is an unconditional bounded classification. It does not use abc.

## Published inputs

1. Nair–Shorey, [J. Number Theory 159 (2016), 307–328](https://doi.org/10.1016/j.jnt.2015.07.014), prove the classification for (n\le e^{80}) and bound the gap outside that range by (d=n-a_1\le(1/\log 2+0.2658)\log\log n). Their [2018 restatement, pp. 1–2](https://publi.math.unideb.hu/paper/2192/download/10_5486_PMD_2018_7582.pdf) records the gap inequality and the four tuples. In particular (e^{80}>2^{115}), and the gap bound is strictly less than 10 for (n<2^{290}): use (1/\log 2+0.2658<1.72), (290\log 2<203<e^{5.4}).
2. Lehmer, [Illinois J. Math. 8 (1964), 57–79](https://doi.org/10.1215/ijm/1256067456), Tables IA–IB: if (n(n-1)) is 41-smooth, then (n\le 63,927,525,376).

## Reduction and certificates

Cancel (a_1!), writing (R=\prod_{i=0}^{d-1}(n-i)=\prod_{j=2}^t a_j!).
For a prime (p), choose a slot (i_0) maximizing (v_p(n-i)). For each other slot (i), (p^{v_p(n-i)}) divides both (n-i) and (n-i_0), so divides (i-i_0). Thus the sum of valuations on the other slots is at most (v_p(i_0!(d-1-i_0)!)\le v_p((d-1)!)).
If (2^k\le n<2^{k+1}), it follows that (v_2(R)\le b=k+v_2((d-1)!)). Every residual factorial argument satisfies (v_2(a_j!)\le b), so (a_j\le2b+1) since (\lfloor a_j/2\rfloor\le v_2(a_j!)).

**Upper product bound.** For every (b,c,p), let (D_p(b,c)) be the largest product of factorials having valuation costs at most (b) at 2 and (c) at (p). All products include the empty product. Start with 1 at every cell and add factorial types in increasing order. For a new type (j!) of costs (s=v_2(j!)>0,t=v_p(j!)), the updated value is the maximum of the old value and (j!) times the updated value at ((b-s,c-t)), if both indices are nonnegative. Induction on types and then on (b) proves the recurrence (split on whether the product uses the new type). All relevant types are covered by the (2b+1) bound. The dyadic lower bound on the block is (L=\prod_{i=0}^{d-1}(2^k-i)). For (7\le d\le9) and (115\le k\le289), the exact check gives (D_2(b,b)<L), hence no solution in those 525 bins.

**Lower valuation bound and CRT.** For (3\le d\le6), first discard the bins with (D_2(b,b)<L). In the other bins, for each tested prime (p) find the first (c) for which (D_p(b,c)\ge L). Monotonicity implies (v_p(R)\ge c). The slot argument forces (n\equiv i\pmod{p^{c-v_p((d-1)!)}}) for some (0\le i<d) when the exponent is positive. Take distinct prime powers whose product exceeds the top of the bin. Enumerate every combination of slots and use the unique CRT representative in ([0,M)). Every endpoint in the bin must appear here. At each surviving endpoint, strip all prime factors up to the largest argument allowed by (v_2(a_j!)\le b); a remaining factor greater than 1 rules out the required equality.

**Gap 2.** If (a_2\le42), the residual block (n(n-1)) is 41-smooth and Lehmer excludes the new range. Otherwise (43!\mid n(n-1)). Since adjacent integers are coprime, every full prime power dividing (43!) lies on exactly one side. Enumerate the (2^{14}\) choices by CRT modulo (43!), retain (2^{115}\le n<43!), and apply the same smoothness obstruction. All are excluded.

## Replay

Run `python3 verify.py` and `python3 -O verify.py`. The checker uses integer arithmetic only. The exact arithmetic does not independently regenerate the two published results used above. It checks the four positive examples, the knapsack recurrence against direct enumeration at small budgets, and CRT coverage against a direct small-modulus control. The upper endpoint is strict.

The replay is an independent bounded continuation of the gap/short-block direction Sven relayed from Claude; prior work and compute overlap beyond the sources above have not been audited. The final cutoff is about (6.04\times10^{52}), roughly (1.09\times10^{18}) times (e^{80}), not a bound on every possible solution. The stated strict cutoff is (43!).
