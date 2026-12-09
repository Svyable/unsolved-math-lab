# QN-26: Sharp gate-calibration risk can require many independent jumps

## Statement

Use the fixed d-dimensional pure-state survival-loss model of [QN-23](QN-23-ZERO-GAP-TANGENT.md), with d≥3, d basis probes of equal weight 1/d, and real equicorrelation Gram matrix G=(1−c)I+c 11ᵀ, where −1/(d−1)<c<1 and c≠0. Write g₊=1+(d−1)c, g₋=1−c and gmax=max(g₊,g₋). The connected overlap graph gives exact identification. The unrestricted leading coefficient C_R of the Haar-infidelity risk is given by [QN-25](QN-25-GRAM-COVARIANCE.md).

The **unique** maximizing covariance of the traceless invisible jumps is a positive multiple of I−11ᵀ/d. Thus d−1 independent jumps are necessary and sufficient to attain C_R. In fact, for a cap of r on the number of independent traceless jumps, with 1≤r<d−1, the restricted coefficient C_R^(r) satisfies

    C_R^(r) / C_R ≤ [1+γ (1/r−1/(d−1))]^(−1/2) < 1,
    γ = 1/[gmax(1/g₊ + 1/((d−1)g₋))].

The same gap holds for actual alternative channels of Kraus rank at most r+1, in the limit ε→0. For instance, when d=3 and c=1/2, Kraus rank at most two captures at most √(6/7) of the worst leading Haar risk. This quantitative bound need not be sharp under the rank cap. No empirical or hardware claim.

The missing step after QN-25 was to separate “a symmetric optimizer exists” from “all optimizers must be symmetric.” Simply averaging low-rank covariances doesn't do that: it can increase rank, and complex rank-one covariances can have real parts of rank two. The proof instead uses coercivity on the whole Hermitian centered covariance space.

## 1. The minimum drift cost is a strictly positive quadratic form

Extend the QN-25 drift minimization to all Hermitian K with K 1=0, without requiring PSD for this step. Let D(K) denote the minimum value of (1/d)Σ_j R_{·j}* G⁻¹ R_{·j} over R,θ satisfying the linear QN-25 equations. Every K has a feasible choice, because θ=0 and half the prescribed Hermitian off-diagonal part for R realizes it. In the finite-dimensional real Hilbert space of complex R with zero diagonal, the admissible R form an affine space with a fixed linear direction space: the theta differences produce a fixed subspace. Orthogonal projection onto the complement of that direction space gives the unique minimal R, linearly in K. Consequently D is quadratic.

Quantitative coercivity is particularly clean in the equicorrelation case. Write P=I−11ᵀ/d. Set Δ_ij=K_ii+K_jj−2 Re K_ij. Then the real part of B=R+R* is cΔ/2 (diagonal zero); double-center to obtain P Δ P=−2 Re K. Orthogonal projection contracts Frobenius norm, so ||Re B||_F ≥ |c| ||Re K||_F. The imaginary part of B is −c times Im K plus a real scalar multiple of the skew matrix of potential differences θ_j−θ_i. The two skew matrices are Frobenius-orthogonal: every row and column sum of Im K vanishes by centering and skew symmetry. Hence ||Im B||_F ≥ |c| ||Im K||_F. On the other hand ||R+R*||_F≤2||R||_F. The cost of any R is at least ||R||_F²/(d gmax), so

    D(K) ≥ [c²/(4d gmax)] ||K||_F².

This applies to differences of covariances as well as to positive ones. The bound excludes invisible complex directions that would otherwise undermine uniqueness.

## 2. Exact symmetric projection and loss of rank

The form D is invariant under simultaneous permutations of the two matrix indices, by invariance of G, weights and constraints. Its polarization makes the permutation average an orthogonal projection in the D inner product, so with H=K−K_sym,

    K_sym = (tr K)/(d−1) P,       D(K)=D(K_sym)+D(H).

The objective Tr[G⁻¹(G⊙K)]/(d+1) is invariant linear, hence depends only on tr K and is a positive multiple of it on PSD K. From the symmetric drift calculation in QN-25,

    D(K_sym)=q₀ (tr K)²,
    q₀= [c²/(4d)]·[1/g₊ + 1/((d−1) g₋)].

Maximizing trace under D(K)≤1 gives the unique symmetric covariance with trace q₀^(-1/2). If K has rank at most r and is PSD, Cauchy–Schwarz on its positive eigenvalues gives

    ||H||_F² = Tr K²−(tr K)²/(d−1)
              ≥ (tr K)² [1/r−1/(d−1)].

Substitute the coercivity estimate into the orthogonal decomposition. This gives exactly the rank gap above, with γ=(c²/(4d gmax))/q₀. For d=3, c=1/2 we have gmax=g₊=2, g₋=1/2, γ=1/3 and r=1 gives the factor √(6/7). At r=0 only K=0 is possible and the square-root coefficient vanishes. When d=2, there is just one nonzero covariance direction and no intermediate positive rank cap.

## 3. Interpret the rank cap for channels, not just generators

A jump covariance K has rank equal to the dimension of the span of the centered eigenvalue lists, and hence to the rank of the QN-23 tangent block T, because mapping a list via U diag(l) U⁻¹ is injective; conjugation of a Gram matrix does not change rank. Thus r is exactly the number of independent jumps in a minimal tangent decomposition.

For a sequence of channels with Kraus rank at most r+1 and loss at most ε→0, take the QN-23 canonical Kraus decomposition. Its scalar trace-bearing component is nonzero near Id and the residual positive block S has rank at most r (equivalently, use the Schur complement of the scalar diagonal block of the Choi matrix). The scaled blocks S/√ε have convergent subsequences by QN-23 compactness, and rank≤r persists at their limits since all (r+1)-minors vanish. Each limit therefore has Haar coefficient bounded by the r-rank tangent optimum. Conversely the QN-23 realization of any rank-r feasible tangent uses one drift Kraus operator and at most r jump operators, so the rank-constrained asymptotic coefficient equals that optimum. The symmetric unrestricted tangent is realizable with d Kraus operators, completing the necessity/sufficiency claim.

## Prior art and replay

[Mayer–Knill](https://arxiv.org/abs/1805.04491) give the identification criterion; [Lin–Li](https://arxiv.org/html/2611.40682v1) establish the survival-loss square-root regime and give explicit invisible dissipators. The added result here concerns the **minimum number of independent jumps at the sharp leading average-infidelity risk** and a quantitative strict gap for lower Kraus ranks, not the exponent, the diamond norm, or a first historical priority claim.

Written proof, not Lean-certified. Run node research/physics-counterexamples/gram-covariance-rank-gap.mjs for exact residual coefficient checks. Those checks do not replace the projection argument. Next target: solve the actual low-rank optimization rather than its upper bound, or obtain the exact diamond coefficient for the two-probe qubit.
