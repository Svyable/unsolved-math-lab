# Continuous exact Hardy certificates from pinned moments

[Kovalev (6.6)](https://arxiv.org/html/2607.17373v1#S6) holds for every real matrix pair in dimensions 7 through 32. Together with the prior dimension-three through dimension-six results, this gives the sharp constant one in dimensions 3 through 32, attained by the identity. By exact rank compression, **both operands of any counterexample must have ordinary rank at least 33**. This is a deterministic arithmetic proof with the following continuous enclosure arguments, not a floating search, Lean kernel check, external referee report, or claim for all dimensions.

## 1. Two-variable box cover and majorization

Use [the pinned moment envelopes](PINNED-MOMENT-ENVELOPES.md). Write β for the mass-one squared singular values of the H₁ operand, m for its greatest entry, and τ for the sum of squares of the tail normalized by its mass 1−m. The rank-one endpoint m=1 is the tail-zero limit (any τ can be used there). Parametrize τ by q∈[1/(n−1),1] via

    τ = q² + (1−q)²/(n−2).

This is monotone and covers τ∈[1/(n−1),1]. The untruncated maximum tail (without a cap) has one entry q and all other entries equal. For the upper dual bound, let U be the exact capped maximizing spectrum; it has j entries equal to m, one entry b, and r−1 equal entries a, where r=n−j. If r>1, the residual mass S and square sum W give

    S=1−jm,  W=(1−m)²τ−(j−1)m²,
    b = [S + √((r−1)(rW−S²))]/r,   a=(S−b)/(r−1).

For r=1 use b=S. The extremizer algorithm tries increasing j and stops as soon as its untruncated maximum is at most m. For fixed m, U increases in majorization as q increases: within one cap-count stage b increases and the remaining a decreases, increasing every sorted partial sum. At b=m the two adjacent stage formulas agree (the new residual tail is flat), so the majorization also holds across every change of j. The H₄ dual is Schur-concave in β: the coordinate gradient from the pinned-envelope proof is decreasing with β, which is the standard two-coordinate transfer test. Hence the dual upper bound on a box can use its smaller q endpoint, reducing interval loss. This smaller q is feasible whenever the actual q is, because tail square sums in the mass-and-cap polytope fill the interval from the flat minimum to the packed maximum.

For H₁ use the packed *minimum* tail at the larger q endpoint. The packed tail increases in majorization with τ: if its largest weight is u, its sorted partial sums are min(iu,1); u is increasing because it inverts the maximum square mass under a cap. The Gaussian square-root mean, and equivalently the spherical H₁, is concave and symmetric in the squared spectrum and therefore decreases under majorization. Having fixed the packed tail at the upper q endpoint, the full squared spectrum is affine in m; concavity bounds its H₁ from below by the smaller of its two m-endpoint values. These endpoint spectra need not obey the cap: they are only comparison distributions with the fixed packed tail. Round τ upward here, and round the packed entries downward (for its one partial entry, subtract an *upper* bound on the repeated weights) before evaluating.

The starting square is m between the exact reciprocal stable-rank threshold and one, q between 1/(n−1) and one. Smaller m is already proved by [the stable-rank result](MOMENT-REFINED-STABLE-RANK.md). A box is eliminated only by a necessary cap inequality or by proving no branch j is possible, or it is accepted with a lower H₁ versus upper dual certificate. Else it is quartered. For possible j at the fixed lower q, the checker encloses S,W and hence b in directed rational intervals. It may drop a branch with impossible residual mass, residual square sum below S²/r or above mS, or b necessarily above the cap. It stops considering larger j only when b is at most the cap throughout the box for all feasible inputs that could reach this stage.

## 2. Affine upper dual bound

Let D_*(β) denote the spherical H₄ dual paired with the trace divided by n, on the singular values √β_i. (This is the dual itself, not divided by the spherical RMS.) For any nonzero probe A₀, put S₀=Σ a₀ᵢ², D₀=S₀²+2Σ a₀ᵢ⁴, and dᵢ=S₀+2a₀ᵢ². For any trial A, Cauchy–Schwarz on (Σ aᵢ²,√2 a₁²,…,√2 aₙ²) and the analogous vector of A₀ gives

    sqrt[(Σ aᵢ²)²+2Σ aᵢ⁴] ≥ (Σ dᵢ aᵢ²)/sqrt(D₀).
    (Σ aᵢ√βᵢ)² ≤ (Σ dᵢ aᵢ²)(Σ βᵢ/dᵢ).

The spherical fourth moment formula then implies the exact bound

    D_*(β)^4 ≤ [(n+2)/n³] D₀ (Σ βᵢ/dᵢ)^2.

The sum is affine **before** squaring. On the branch (m repeated j times,b,a repeated r−1 times), use (r−1)a=1−jm−b exactly. The bound depends affinely on m,b, so appropriate corners upper-bound it without overcounting mass. The checker chooses a rational probe with equal amplitudes on the flat tail; a floating-point iteration is only a guess for this probe. It rounds the positive inverse dᵢ upward and verifies the resulting affine bound and fourth-power comparison by integers. The bound is valid for any nonzero probe and does not trust the numerical iteration.

## 3. Directed spherical H₁ bound

After rounding squared endpoint weights downward, scale the top weight to one, round other singular values downward and put zᵢ=1−bᵢ² for the n−1 other singular values. With f_j=[t^j]Π(1−zᵢt)^(−1/2), the spherical Dirichlet moments give

    H₁ = 1 − Σ_(j≥1) binom(2j,j)/(4^j(2j−1)) · [j!/(n/2)_j] f_j.

For the rank-one reference, f_j°=((n−1)/2)_j/j!. The ratio f_j/f_j° is the j-th moment of a convex combination of the zᵢ with independent normalized Dirichlet weights, hence nonincreasing in j. Use the first 24 or 64 terms exactly with directed rounding, then bound the whole omitted tail by the rank-one tail times the ratio at the next j. The reference E|U₁| begins at 1/2 for n=3 and 4/(3π) for n=4 and multiplies by n/(n+1) when n increases by two. For even n use π<22/7 in the direction giving a lower bound. The normalization multiplier is also rounded downward.

## Replay and conclusion

Run `node research/hardy-matrix-upper/pinned-envelope-exact.mjs 7`; pass another dimension to replay its continuous cover. The proof script fails on any unresolved leaf. The replayed interval 7–32 used 56,980 certified boxes and 718 infeasibility prunes, with maximum dyadic depth 11. All 26 completed cleanly; see [the exact run totals](pinned-envelope-7-32.json). To replay all 26 from the repository root, run:

    for n in $(seq 7 32); do node research/hardy-matrix-upper/pinned-envelope-exact.mjs "$n" || exit; done

The affine bound is the key improvement over componentwise upper bounds: it does not invent extra spectral mass when two branches meet. Rank compression then gives the stated necessary rank threshold for all larger dimensions. The remaining conjecture is not addressed by extrapolating these finite checks.
