# How the computational engine supports the "all n" conjecture

**Date:** 2026-04-15  
**Status:** research note (not a proof claim)

## What the engine does

The `computation/erdos261/` toolkit provides three independent methods for
finding representations  n / 2^n = sum a_i / 2^{a_i}:

1. **Greedy algorithm** — for each n, greedily selects the smallest valid a_i
   at each step. This follows Borwein–Loring (1990) Algorithm 1 and the
   Mathematica implementation of Tengely–Ulas–Zygadło (2020).

2. **Borwein–Loring family** — directly generates and verifies the infinite
   family n = 2^M − M − 1 for any M ≥ 3.

3. **Exhaustive backtracking** — finds all k-term representations for a given
   n, using the structural bounds of Tengely–Ulas–Zygadło (2020) to prune the
   search space.

All arithmetic is exact (Python `fractions.Fraction`), so a reported solution
is a proof that the identity holds for that specific n.

## What this evidence means for Question B

Question B asks: does *every* positive integer n have a representation?

The greedy survey confirms solvability for every tested \(n\ge 2\) up to whatever bound is
reached, provided the returned representation has at least two terms. Tengely–Ulas–Zygadło (2020) previously verified \(n \le 10^4\) in that problem-theoretic sense. This
engine can independently reproduce and extend that verification.

**This is computational evidence, not a proof.**  Each individual verification
is exact and rigorous — for that specific n, the representation is
mathematically certified. But the collection of finitely many verifications
does not constitute a proof of the universal statement.

The obstruction to a general proof is that the greedy algorithm's termination
for all n is equivalent to Borwein–Loring Conjecture 1, which concerns the
dynamics of the map a ↦ 2(a mod n). This is a problem analogous in structure
to the Collatz conjecture, and no general termination proof is known.

## What the engine does NOT show

- It does not prove Question B for all n.
- It does not resolve Borwein–Loring Conjecture 1.
- It does not address Question C (uncountably many representations for a
  rational).
- Finding solutions for large n does not extrapolate to all n; the greedy
  algorithm could in principle fail for some n outside the tested range.

## How to interpret the results honestly

The appropriate framing is:

> "Computational search using exact arithmetic confirms that every tested \(2 \le n \le N\)
> has at least one representation with at least two terms. This extends the numerical evidence
> supporting the conjecture that all \(n \ge 2\) are representable, but does not
> constitute a proof."

Any stronger claim would be an overstatement of the evidence.

## Potential research directions the engine enables

1. **Extending the verification frontier** — running the greedy survey for
   larger n systematically extends the known evidence base.

2. **Structural analysis** — the exhaustive search reveals the full solution
   landscape for small n, making patterns in solution structure visible.

3. **Testing heuristics** — one can measure how the number of terms k(n),
   the maximum a_k, and the number of representations N(k) scale with n,
   providing empirical input for conjectures about asymptotic behavior.

4. **Reproducing known results** — independent verification of the
   Tengely–Ulas–Zygadło enumerations (k ≤ 8) strengthens confidence in both
   the published results and this implementation.

## References

- Borwein–Loring (1990), Conjecture 1 and Algorithm 1
- Tengely–Ulas–Zygadło (2020), Theorems 2.1, 2.5, 2.8, and 3.5
- [Erdős Problems #261](https://www.erdosproblems.com/261)
