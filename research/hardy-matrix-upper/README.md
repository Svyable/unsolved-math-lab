# Matrix Hardy upper inequality: exact rank compression

**Latest result:** A computer-assisted proof package now covers the real upper inequality in **every dimension n≥3**. [Start with the consolidated proof map](UNIFIED-CONCENTRATION.md): one exact concentration checker for every \(n\ge21\), the stable-rank-four result, and the existing small-dimension checks. The [original complete cover](ALL-DIMENSIONS.md) remains a cross-check. [All equality cases](REFEREE-AND-EQUALITY.md) are now classified. It is not a proof of the lower inequality and has not been externally reviewed or fully Lean-checked.

**Target.** Kovalev's [equation (6.6)](https://arxiv.org/html/2607.17373v1#S6) asks whether |tr(AᵀB)|/n ≤ H₄(A)·H₁(B) for real n-by-n matrices, n≥3. Here H_p(A)=(E|AU|^p)^(1/p) for U uniform on the unit sphere. The absolute-value form is equivalent since A can be negated. Cinna Davis's [separate lower-bound counterexample](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/) does not decide this upper inequality. The original rank reduction is recorded below; the later proof package settles the upper bound only.

**Formalization map:** The [pinned half-moment](PINNED-MOMENT-LEAN.md), [finite dual bound](DIRECT-DUAL-LEAN.md), and [dimension normalization arithmetic](RADIAL-FACTOR-LEAN.md) now have separate Lean checks. The [Gaussian-to-sphere measure bridge and chi moments](GAUSSIAN-POLAR-LEAN.md) are now checked as well. The [finite overlap inequality for singular-value alignment](ORDERED-OVERLAP-LEAN.md) is now checked. The [matrix trace and Gaussian moment reductions for supplied SVDs](TRACE-AND-GAUSSIAN-ALIGNMENT-LEAN.md) are now checked. Constructing ordered SVDs and replaying the continuous box evaluator remain outside the assembled Lean proof. These links track proof components, not independent certification of the full matrix theorem.

## Exact reduction

For nonzero A,B let C_(n,r) be the supremum of the trace-to-product ratio when the smaller rank is at most r, and write C_n=C_(n,n). Let G_n be a standard real Gaussian vector, R_n=|G_n|, and put

    F_n = (n(n+2))^(1/4) E R_n / n.

Then C_(n,r)=(F_n/F_r) C_r for 1≤r≤n. In particular F_n decreases strictly for n≥2. Every counterexample of smaller rank at least three therefore compresses to a strictly worse ratio if the rank is below the original dimension. It suffices to search positive diagonal full-rank pairs in each dimension n≥3, once the at-most-two-rank case below is excluded.

**Proof.** Use von Neumann's trace inequality to align the nonnegative singular-value lists without decreasing the ratio. The spherical norms depend only on the respective singular values, and deleting entries weakly lowers either norm. With one list supported in the first r coordinates, delete all entries of the other after r, without changing the aligned numerator. This gives the upper comparison, and extending any diagonal r-dimensional pair by zeros gives the reverse. Lastly write G_n=R_n U_n with independent radius and direction. The Gaussian moments in the two denominators factor by the respective moments of R_n, and after padding their remaining Gaussian factors are unchanged. Since E R_n⁴=n(n+2), the ratio scales exactly by F_n/F_r.

For strict monotonicity, the Gamma recurrence gives E R_(n+2)/E R_n=(n+1)/n and hence

    F_(n+2)/F_n = ((n+4)/n)^(1/4) (n+1)/(n+2).

Let a(x)=log((x+2)/(x+1))−(1/4)log((x+4)/x). For integer n≥2, a(n)=log F_n−log F_(n+2)>0: multiplying out the fourth-power comparison yields 2n³+4n²−n−4>0. Also a'(x)=1/[x(x+4)]−1/[(x+1)(x+2)]<0 for x>2. Thus a(n)>a(n+1). For d_n=log F_n−log F_(n+1), one has d_n−d_(n+2)=a(n)−a(n+1)>0. Finally F_n→1: `E |R_n/√n−1| ≤ E |R_n²/n−1| ≤ √(2/n)`. Telescoping d_n over its parity class and taking the limit gives d_n>0.

## Sharp all-dimension rank-two barrier

[Brevig–Ortega-Cerdà–Seip](https://arxiv.org/abs/2011.10967) give the sharp dimension-two constant π/(2·6^(1/4)), which Kovalev records as (6.2). The aligned rank-one pair attains this constant (or evaluate directly in Gaussian coordinates). The exact comparison gives

    C_(n,2) = F_n / (3^(1/4) √(2/π)).
    C_(n,2) ≤ C_(3,2) = (80/81)^(1/4) < 1    for n≥3.

Indeed E R₃=2√(2/π), so the fourth power of the n=3 bound is 2⁴·5/3⁴=80/81. Thus **neither matrix of any upper-bound counterexample can have rank at most two**. This is a sharp bound for the stated rank class; the two-dimensional exception from the source is not a new counterexample.

## A second ruled-out region: infinitesimal departures from equal singular values

For each fixed n>2, normalize the two positive aligned spectra to have mean one, write them as 1+a_i and 1+b_i with zero-mean a and b, and write μ for coordinate average. At the pair of all-one spectra, the product-minus-trace gap has quadratic part

    ((n+6)/(2(n+2))) μ(a²) + (n/(2(n+2))) μ(b²) − μ(ab).

To see this, use E Σ a_i U_i²=0 and E(Σ a_i U_i²)²=2μ(a²)/(n+2). Expanding the fourth power under the expectation for H₄ and the square root under the expectation for H₁ gives the two coefficients. The quadratic form is positive definite because n(n+6)−(n+2)²=2(n−2)>0. The Taylor remainder is order at least three for fixed n in this neighborhood (the squared norm under the root stays bounded away from zero). Therefore there is a genuine neighborhood with no counterexample, not just a diagonal direction test. Alignment shows misalignment cannot create one there. This gives no dimension-uniform radius.

## Search, audit, and next step

- `node exact-check.mjs`: exact BigInt replay of the normalization comparisons, rank-two constant, and Hessian determinant for 9,999 integer dimensions. The formulas above provide the unbounded proof.
- `node numerical-search.mjs`: 4,200 aligned spectral probes across n=3,4,5,6,8,12,24, including the all-one benchmark. For each B-spectrum, the A optimization uses its one-dimensional normalization equation from the stationary H₄ dual problem. The H₁ moment is approximated using the Gaussian Laplace integral and Simpson quadrature. No ratio clearly above one was observed. This is scouting only: neither quadrature nor parameter coverage is rigorous.
- The primary paper poses the upper inequality separately; the 2020/2021 two-dimensional result is classical input. The checked prior work identified no matching dimension-monotonic rank compression for the remaining upper question. No priority, Lean, or general upper-bound claim.
- Next: full-rank positive diagonal n=3 away from the scalar neighborhood, using interval quadrature or validated reduction of the number of distinct singular values. Higher-dimensional rank-two searches cannot produce this counterexample.

### Dimension-three follow-up

[The full repeated-singular-value slice](AXISYMMETRIC-3.md) is now proved by a one-dimensional dual reduction and an exact continuous certificate. The all-distinct case was then covered by the [full dimension-three certificate](DIMENSION-3.md).

### Repeat the proof check

From the repository root, with Node.js 18 or later and no package install:

    node research/hardy-matrix-upper/replay.mjs

This runs the rank arithmetic, repeated-value certificate, and full
dimension-three through dimension-six certificates. The repository CI runs the same command.
The numerical scout is intentionally separate.

### Dimension-free follow-up

[Stable rank at least 33 on the H₁ operand](STABLE-RANK.md) suffices for the upper inequality at arbitrary matrix size. The result is analytic; the common replay also checks its exact constants and pointwise polynomial identity.

### Dimension six

[Exact dimension-six proof](DIMENSION-6.md) covers all real 6×6 pairs, forcing both ranks at least seven for any upper-side counterexample. The full replay takes several minutes.

### Gamma-envelope strengthening

[The gamma lower envelope](GAMMA-ENVELOPE.md) improves the sufficient stable rank of the H₁ operand from 33 to 11 in every dimension, and to 10 from dimension 28 onward. Exact small certificates verify both thresholds.

### Moment-refined stable rank

[Moment-refined gamma comparison](MOMENT-REFINED-STABLE-RANK.md) proves stable rank six by a short uniform analytic argument, and stable ranks five, four and three at dimensions at least 9, 16 and 120 respectively. The exact rational replay checks the latter three certificates.

### Sharp pinned moment envelopes

[Pin the largest weight and the squared mass](PINNED-MOMENT-ENVELOPES.md): exact separate extrema for the H₁ lower and H₄ dual upper values reduce a sufficient comparison to two variables per dimension. The floating scout is not a proof of that comparison.

### Exact pinned comparison through dimension 32

[Continuous pinned-envelope certificate](PINNED-ENVELOPE-EXACT.md) proves dimensions 7–32 using exact lower H₁ and affine upper dual enclosures, closing the full two-variable cover in each certified dimension. This raises the global ordinary-rank barrier to 33.

### Dimension-uniform high-spike region

[One-spike guardrail](HIGH-SPIKE-GUARDRAIL.md) covers every dimension when the largest squared singular value of B carries at least 797/1000 of its energy.

### Middle strip, all large dimensions

[Split-tail comparison and complete dimension cover](ALL-DIMENSIONS.md) use a directed gamma lower bound and diffuse-tail dual upper bound, and cover dimensions 33–36 by restricting the tail parameter in the same checker.
