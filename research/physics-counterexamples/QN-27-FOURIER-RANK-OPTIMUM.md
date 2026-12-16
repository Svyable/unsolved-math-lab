# QN-27: Exact low-rank calibration risk, attained by Fourier modes

## The theorem

Use the ideal pure-state survival-loss model of [QN-23](QN-23-ZERO-GAP-TANGENT.md). Take d≥2 equally weighted basis probes with Gram matrix G=(1−c)I+c 11ᵀ, −1/(d−1)<c<1 and c≠0. Put g₊=1+(d−1)c and g₋=1−c. Write C_R for the unrestricted coefficient of √ε in worst Haar-average gate infidelity, found in [QN-25](QN-25-GRAM-COVARIANCE.md). Write C_R^(r) for the same coefficient when the alternative channels have Kraus rank at most r+1.

For every 1≤r≤d−1, **exactly**

    C_R^(r) / C_R =
      sqrt[(1/g₊+1/((d−1)g₋)) / (1/g₊+1/(r g₋))].

At r=0 the coefficient is zero; at r≥d−1 it saturates. For the symmetric qutrit c=1/2 a two-Kraus channel captures exactly √(3/5) ≈ 77.5% of worst leading risk, sharpening the earlier ≤√(6/7) bound. For fixed positive c<1 and fixed r, the squared ratio is asymptotic to r/(cd) as d grows. Thus a fixed-rank model can miss essentially all the leading risk across this family. This last comparison concerns the sequence of fixed-menu leading coefficients; it does not exchange the d→∞ and ε→0 limits.

## 1. Solve the drift minimization without changing the admissible set

By [QN-25](QN-25-GRAM-COVARIANCE.md) and [QN-26](QN-26-MINIMUM-JUMP-RANK.md), we maximize a positive multiple of tr K over PSD K with K 1=0, rank K≤r and minimal drift budget D(K)≤1. For the proof of the exact D formula one may allow any centered Hermitian K. Write v=diag K as a real vector, t=tr K, δ=v−(t/d)1, e=1/√d·1, and P=I−ee*. With θ=0 the required Hermitian drift sum is

    B=R+R*=(c/2)(v1ᵀ+1vᵀ)−cK.

This identity is valid on the diagonal too, where both sides are zero. With nonzero θ the additional term is pure imaginary and entirely between e and e-perp, since it is i times a scalar multiple of the skew difference matrix θ1ᵀ−1θᵀ. In the decomposition ℂe ⊕ e-perp,

    e*B e = ct,         P B e=(c√d/2)δ,         P B P=−cK.

The middle component is real; the extra θ term is purely imaginary. These assertions use a real orthonormal eigenbasis of G.

First drop diag R=0, minimizing (1/d)tr(R* G⁻¹ R) with R+R*=B. In the eigenbasis of G this is an independent sum over rows, with weights 1/g_i. Diagonal entries are best at B_ii/2; on each off-diagonal pair minimizing |R_ij|²/g_i+|R_ji|²/g_j with R_ij+conj(R_ji)=B_ij gives

    R_ij = (g_i/(g_i+g_j)) B_ij,
    minimum drift = (1/(2d)) Σ_{i,j} |B_ij|²/(g_i+g_j).

This is the equality case of a two-term weighted Cauchy inequality, valid also for complex entries. The theta term cannot improve this relaxed optimum: it adds a nonnegative weighted squared imaginary norm just in the middle block, orthogonal to the real middle component. At θ=0 the relaxed minimizer satisfies the omitted constraint in the original probe basis. Its real part has zero diagonal by the symmetric-part equation B_ii=0 in that basis. The imaginary part of B is confined to PBP, where g_i=g_j=g₋, so the minimizing imaginary part of R is exactly half the imaginary part of B; both diagonals already vanish. Thus the relaxation is exact, including for complex K.

Substituting the three blocks gives

    D(K) = c² t²/(4d g₊)
           + c² ||K||_F²/(4d g₋)
           + c² ||δ||₂²/[4(g₊+g₋)].

In particular the old coercivity bound loses information about which eigenspace pays for each part of the covariance.

## 2. The Fourier construction attains every rank

At fixed t>0 and rank K≤r, the PSD eigenvalue inequality gives ||K||_F²≥t²/r, with equality iff K=(t/r)Π for some rank-r orthogonal projection Π. The last term is nonnegative, with equality precisely at constant diagonal. Both equalities can be attained simultaneously for every r: take Π onto any r nonconstant columns of the complex d×d Fourier matrix. Each selected column is orthogonal to e, the columns are mutually orthonormal by the root-of-unity sum, and each has squared coordinate magnitude 1/d. Consequently Π 1=0 and diag Π=(r/d)1. No existence of a real flat projection is needed, since the noise is complex. This also characterizes all maximizing covariances at every positive rank cap: they are positive rescalings of centered rank-r orthogonal projections of constant diagonal.

The minimum budget at trace t is therefore (c²t²/(4d))(1/g₊+1/(r g₋)). The objective is a fixed positive multiple of t by permutation invariance, so enforce D=1 at the maximum. Comparing with r=d−1 gives the stated ratio. The Choi block and realization argument in QN-26 applies without changes: on bounded-rank channel sequences the limiting tangent keeps that rank bound, and any rank-r tangent is realized using at most r+1 Kraus operators. There is no additional spectral obstruction in passing from a covariance to an actual channel family.

## Scope, sources, and replay

[Mayer–Knill](https://arxiv.org/abs/1805.04491) supply basis-probe identification, and [Lin–Li](https://arxiv.org/html/2611.40682v1) supply the broad zero-complex-gap square-root regime and examples of dissipative cancellation. The result here is the exact leading average-infidelity coefficient under **every Kraus rank cap** for the symmetric basis family, not a first square-root exponent or a hardware claim. No priority or external referee claim.

Run node research/physics-counterexamples/gram-fourier-rank-optimum.mjs for exact rational drift-block checks and the root-of-unity orbit count checks. The algebraic proof is written, not Lean-certified. The sharp diamond coefficient for two basis probes and general nonsymmetric probe design remain separate open targets.
