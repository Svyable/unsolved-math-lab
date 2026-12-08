# Referee pass: the every-seed result and the two sieve losses

This is an internal paper-proof check of [Theorem G](NEXT-TERM-GAP.md), not external review, a Lean verification, or a priority claim. The mod-4 condition is corrected in the main note. The existing CRT choice already enforced it.

## 1. The bound actually gives many extensions in every long enough window

For the parameters `K=k+1, W, Π, R` of Theorem G, take any integer `X ≥ M` and let `D=W/Π`. In the integer window `(X,X+H]`, the very same sieve gives a legal count strictly larger than

    H/(2D) − 3 K R √H − (3/2) K √X.

Indeed, the CRT interval estimates are translation invariant. The only use of the position of the interval is the upper cutoff for an offending prime: since `a ≤ M ≤ X` and `x ≤ X+H`, both `x+a` and `2x` are at most `2(X+H)`. The tail-prime argument can therefore be repeated with `X` in place of `M`. The strict inequality uses the positive slack in the main term after the two Bonferroni comparisons and the union bound.

In particular, if `H ≥ (24 K R D)² + 12 K D √X`, each error term is at most `H/(8D)`, so there are **more than H/(4D)** legal terms. This is uniform over seeds, interval starts, and lengths satisfying the bound. It counts candidate next terms independently: it does not assert that the candidates can all be appended together.

## 2. Arbitrary compatible finite residue profiles occur in actual seeds

Fix a finite list of odd primes. For each listed prime `p`, prescribe a nonempty set `T_p` of at most `k` residues modulo `p²`, such that `0 ∉ T_p` and `T_p ∩ (−T_p) = ∅`. Then there is a `k`-element squarefree-sum seed whose image at each listed prime is exactly `T_p`. Its largest element may be prescribed to lie in any one tuple of the allowed seed residues. Choose the common class 1 or 3 modulo 4.

Proof: choose `k` rows of residue tuples, surjectively in each column, with the specified tuple in the final row. This is possible by making each column separately surjective, even when its size is exactly `k`. Realize the rows in order, always choosing the next integer above the current maximum. At specified primes, every required sum is already nonzero mod `p²`. At every other odd prime the preceding seed occupies at most one element of each opposite pair and no zero, leaving at least one legal class for the new integer. To see that a row can be realized, first handle an auxiliary fixed finite prime cutoff by CRT. Among the progression it defines, the upper limiting proportion excluded by larger primes is bounded by `K Σ_{p>cutoff} p^{-2}`: in `[1,Y]` an excluded class contributes at most `Y/(Wp²)+1` and no relevant prime is larger than `√(2Y)` once `Y ≥ M`. The accumulated rounding error divided by the progression count tends to zero for fixed modulus. Choose the cutoff large enough that this tail proportion is less than one. Induction gives the seed.

Thus a bound stated uniformly for all seeds cannot assume some unproved correlation among their residue patterns at finitely many primes. The phase statement concerns the actual seed-residue tuple, not arbitrary points of its extension sieve.

## 3. Removing the CRT modulus alone leaves an exponential error

Use §2 to choose a seed with `r_p=(p²−1)/2` for odd `p≤z` wherever this does not exceed `k`, and with `r_p=k` for every prime in `(z,w]`, where `z=ceil(√(2k+2))` and `w=4(k+1)`. Thus in the Bonferroni range `f_p=k+1`. The [prime number theorem](https://dlmf.nist.gov/27.12) gives

    λ ≥ Σ_{z<p≤2z} (k+1)/p² ≫ √k/log k,
    Φ = Σ_{z<p≤w} f_p ≫ k²/log k.

The upper estimates in Theorem G give `m=Θ(√k/log k)`. Since the nonnegative sum defining `R` includes the term `Φ^m/m!`, we have `log R ≥ m log(Φ/m) ≫ √k`. The upper bound in Theorem G then gives `log R=Θ(√k)` for these genuine seeds. This is a lower bound on the **proof's error budget**, not on the true discrepancy, and not a disproof of Lemma S.

A small-prime maximum-gap bound by itself also does not supply a lower count after imposing or deleting larger-prime residue classes. The next proof target is a sieve estimate with error `exp(O(√k/log k))`, compatible with conditioning on a large prime square, or a different route that avoids summing the absolute CRT rounding losses. It must improve the displayed `R` budget as well as the single-class CRT loss.

## 4. Prior-art scope

[Konyagin (2004)](https://www.mathnet.ru/eng/im486) studies the maximum size of a finite squarefree-sum set; the paper's finite constructions and Brun-sieve arguments are essential comparisons, not an identification of the uniform window theorem above. [Hu's July claim listing](https://qed.bot/week/2026-W30) confirms a partial claim exists, but its primary write-up was not accessible in this pass. Do not infer priority or disjoint proofs from that.
