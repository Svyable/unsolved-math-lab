# QN-25: From quantum probe calibration to Gram-matrix geometry

## Target and result

Consider a basis of d≥2 unit pure probes ψ_1,…,ψ_d with positive weights w_j, and assume zero survival loss identifies the identity. As in [QN-23](QN-23-ZERO-GAP-TANGENT.md) and [QN-24](QN-24-ALGEBRAIC-SECOND-TERM.md), C_R is the coefficient of √ε in the worst Haar-average gate infidelity for survival loss at most ε, under arbitrary CPTP alternatives. This note turns that coefficient into a Gram-matrix optimization on the covariance of the jump eigenvalues. For real probe Gram matrices it uses only real positive semidefinite matrices and linear constraints with a quadratic budget. In the permutation-symmetric basis it is solved in closed form in every d. In particular, among all normalized two-probe qubit menus the uniquely optimal weights and squared overlap (up to unitary changes and reordering) are

    w_1=w_2=1/2,   |⟨ψ_1,ψ_2⟩|²=1/3,   C_R=4√2/3.

The standard |0⟩,|+⟩ pair has C_R=2, strictly worse in this metric. This is a result about Haar-average infidelity, not the diamond coefficient, sampling complexity, or hardware.

## 1. Parametrize the invisible jumps by a covariance

Let U be the invertible matrix of probe columns and G=U*U their Hermitian Gram matrix. Under the QN-23 tangent constraint, each traceless jump L_b fixes all the probe lines, so L_b U=U diag(l_b), where the vector l_b has coordinate sum zero. The Hermitian matrix

    K_ij = Σ_b conjugate(l_bi) l_bj

is PSD and K 1=0. Conversely every PSD K with K 1=0 has precisely such a Gram factorization and produces an admissible family of jumps. Put Xi=Σ_b L_b*L_b. Then U*Xi U=G⊙K, where ⊙ is entrywise product. The trace in the leading objective is

    Tr Xi = Tr[G^(-1)(G⊙K)].

For a drift A, write Aψ_j=a_jψ_j+r_j, r_j orthogonal to ψ_j, and let R_ij=⟨ψ_i,r_j⟩. The drift condition A+A*+Xi=0 gives Re a_j=−K_jj/2. Write a_j=−K_jj/2+i θ_j. Entrywise the rest of the condition is

    R_ij + conjugate(R_ji) + i(θ_j−θ_i)G_ij
      = G_ij[(K_ii+K_jj)/2−K_ij],       R_jj=0.

The imaginary trace gauge can be enforced by shifting all θ_j by their common mean, which changes no equation or variance. The quadratic calibration budget is

    Q(A)=Σ_j w_j R_{·j}* G^(-1) R_{·j} ≤ 1.

Indeed r_j=(U*)^(-1) R_{·j}. Conversely any feasible R,θ,K defines a drift by its actions on the basis; the equations ensure the trace constraint. Thus maximizing Tr[G^(-1)(G⊙K)]/(d+1) with these constraints is exactly the QN-23 tangent optimization, in both directions.

If G is real, complex conjugation sends solutions (K,R,θ) to (conj K,conj R,−θ) and preserves the real objective and budget. Average a pair with its conjugate: the PSD and linear conditions survive and the quadratic cost cannot increase by convexity. Thus one can set θ=0 and take real K,R. Define Δ_ij=K_ii+K_jj−2K_ij, a matrix of squared Euclidean distances between centered vectors. The entire drift constraint is now

    R+R^T=(G⊙Δ)/2,   diag R=0.

This is the bridge: design of the invisible dissipation is a Euclidean distance-matrix problem; the drift cost is the least norm of a matrix with prescribed symmetric part in the G^(-1) metric. It does not replace the identification hypothesis. A disconnected overlap graph can have nonzero risk already at zero loss.

## 2. Solve every real permutation-symmetric basis

Take w_j=1/d and G=(1−c)I+c 11^T, with −1/(d−1)<c<1 and c≠0. These conditions give d independent unit vectors with all pairwise overlaps nonzero, hence exact identification by [Mayer–Knill](https://arxiv.org/abs/1805.04491). Write g_+=1+(d−1)c and g_−=1−c. Average K,R over simultaneous permutations of their two indices. This preserves the objective, and convexity does not increase the cost. The resulting forms are forced:

    K=k(I−11^T/d),   Δ_ij=2k for i≠j,
    R=(ck/2)(11^T−I),   k≥0.

The basis eigenvalues along 1 and its orthogonal complement give

    Tr Xi = k[1/g_+ +(d−1)/g_− −1],
    Q(A) = c²k²/(4d) · [(d−1)²/g_+ +(d−1)/g_−].

The objective is positive for k>0, so take largest k with Q≤1. The exact result after simplification is

    C_R(d,c)=2√(d−1)[1+(d−2)c+c²] /
             [(d+1)|c| √((1−c)(1+(d−1)c))].

With c→0 from either side this diverges; the limit menu of orthogonal probes is no longer identifying. The other endpoint limits are not uniform in the tolerance ε either.

## 3. Solve all two-probe qubit menus, with arbitrary weights

A choice of phases and basis reduces the two input rays to |0⟩ and c|0⟩+s|1⟩, 0<c<1, s=√(1−c²). Let their weights be p,q. The line-preserving algebra modulo scalars is one-dimensional, with representative J=[[0,1],[0,s/c]]. As in QN-23, recentering the jump by an identity multiple does not change either the generator or drift rejection variance. With jump √κ J we can therefore use drift diag(0,−κ/(2c²))−iH for an arbitrary Hermitian H. Write its Y Pauli coefficient as y. The two real rejection amplitudes are y and y−κ s/(2c); the other Pauli directions contribute only nonnegative squared imaginary parts, which vanish when both other coefficients are zero. Hence

    min_H Q(A)=pq/(p+q) · [κ s/(2c)]²,
    ||J−Tr(J)I/2||_F²=(1+c²)/(2c²).

The scalar limit coefficient is thus

    C_R(c,p,q) = (1+c²)/(3 c √(1−c²)) · √((p+q)/(pq)).

The upper bound is tight because both the drift minimum and jump scale are attainable, and QN-23 realizes the tangent by actual channels. Under p+q=1, the product pq is uniquely maximized at p=q. With x=c²,

    (1+x)²−8x(1−x)=(3x−1)²,

so x=1/3 uniquely minimizes the remaining factor. QN-24 supplies the uniform-in-ε remainder for each fixed menu; no interchange of the limit with optimization over moving probe menus is claimed.

## Verification and relation to the literature

[Lin–Li](https://arxiv.org/html/2611.40682v1) establish the square-root regime for connected basis probes with zero complex gap, and give a dissipative witness for |0⟩,|+⟩; their probe designs on the positive-gap branch address different objectives. The present claim is the exact Haar square-root coefficient and its design optimum for two qubit probes, and exact coefficients in the symmetric d-probe family, using QN-23's full drift/jump cone. No claim of historical priority or external refereeing. The matrix argument is a written proof, not Lean-certified. Replay exact coefficient identities with `node research/physics-counterexamples/gram-covariance.mjs`.
