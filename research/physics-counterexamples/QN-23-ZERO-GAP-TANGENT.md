# QN-23: Exact tangent law for identifying quantum probes

## Target

For a fixed finite family of pure projectors P_j with positive weights w_j in dimension d≥2, use the [QN-22](QN-22-PROBE-VARIANCE-DIAMOND.md) survival loss and variance

    e(Φ)=Σ_j w_j(1−Tr[P_j Φ(P_j)]),
    Q(A)=Σ_j w_j ||(I−P_j)Aψ_j||²,
    F(ε)=sup_{Φ CPTP, e(Φ)≤ε} ||Φ−Id||⋄.

Assume zero loss identifies Id among all channels, but do **not** assume Q has a scalar kernel on complex matrices. Define N={A:Tr A=0, Q(A)=0}. All norms here have no built-in factor of one half. This is a fixed finite-dimensional channel model with exact input and readout, not a statement about hardware or repeated-sample resources.

**Sharp law.** The coefficient is the following maximum, attained:

    C = max ||G||⋄,
    G(X)=A X+X A*+Σ_b L_b X L_b*,
    L_b∈N,  A+A*+Σ_b L_b*L_b=0,  Im Tr A=0,  Q(A)≤1.

Then F(ε)=C√ε+O(ε^(3/4)). In the scalar-kernel case the jumps vanish and this recovers QN-22's spectral-diameter coefficient (QN-22 has a better remainder in that case). With a nontrivial complex kernel, dissipative jumps can increase the coefficient even though the probes identify the ideal channel exactly. For the equally weighted qubit probes |0⟩,|+⟩, one can already certify C≥2√(13+3√17)>10, using a Hamiltonian correction to Lin–Li's dissipator. This is an optimized lower witness on a specified input, not the exact full coefficient for that menu.

The gaps in extending QN-22 were to control jumps which are invisible to first order, prove compactness of the feasible tangent family, and realize every tangent without increasing its leading calibration budget.

## 1. Choi block coordinates and coercivity

Use unnormalized vectorization, so a Kraus K contributes |K⟩⟨K| to the Choi matrix. Let W₀ be the traceless complex matrix space with its Frobenius metric. For Φ close to Id, rotate Kraus indices so K₀ is the only Kraus operator with nonzero trace and has positive trace, and write K₀=I+B. Let S=Σ_{b≥1}|K_b⟩⟨K_b| on W₀. This canonical pair (B,S) is determined by the scalar block and scalar-to-W₀ column of J(Φ): the scalar coefficient of K₀ is the positive square root of the scalar diagonal block, and division of its off-diagonal column by that coefficient gives the traceless part. The remaining block after subtracting |K₀⟩⟨K₀| is S. In particular B,S tend to zero as Φ→Id. Small loss forces Φ→Id by compactness of channels and exact identification. Denote by Γ(S) the CP map supplied by S, and by Ξ(S) its adjoint evaluated at I. These maps are linear in S. Let q(S)=Σ_b Q(K_b), also linear in S. We have exactly

    e(Φ)=Q(B)+q(S),   B+B*+Ξ(S)+B*B=0,
    Φ−Id = (X↦B X+X B*) + Γ(S) + (X↦B X B*).

A first-order pair A,T has T≥0 supported on N, Im Tr A=0, and A+A*+Ξ(T)=0. If Q(A)=0 as well, each operator A and L_b in a rank decomposition of T preserves every probe line. Hence its generator G maps each P_j to a multiple of itself; trace preservation at the generator level forces G(P_j)=0. The semigroup exp(sG) is CPTP for s≥0 by the finite-dimensional [Lindblad generator theorem](https://doi.org/10.1007/BF01608499). It fixes all probes, so exact identification says exp(sG)=Id, hence G=0. In Choi coordinates the W₀-to-W₀ block of J(G) is T and its scalar column gives the traceless part of A. Once T=0, the trace constraint and the real-trace gauge give A=0. Thus the only such pair is zero.

This proves compactness of the feasible set in the theorem: on its closed cone, intersect with ||A||_F+Tr T=1; continuity gives a positive minimum of Q(A) whenever this section is nonempty. (Scaling a pair by a positive number scales its generator and scales Q(A) quadratically.) To get the analogous uniform bound for physical channels, suppose a sequence with loss tending to zero has r=||B||_F+Tr S≫√e. Normalize by r. Along a subsequence the normalized pair converges to A,T of norm sum one. The trace equation linearizes since ||B*B||/r≤r. We have Q(B/r)≤e/r²→0 and q(S/r)≤e/r→0. For a positive T, q(T)=0 says its range lies in N: diagonalize T and use the nonnegative termwise variances. This contradicts the preceding trivial-kernel conclusion. Therefore r=O(√e).

## 2. Match the exact leading coefficient

Let t=√ε and suppose e(Φ)≤ε. Put A=B/t and T=S/t. These have bounded norm, Q(A)≤1, q(T)≤t. Let Π be the orthogonal projection W₀→N, T'=ΠTΠ. The variance has a positive gap on N-perp; hence Tr[(I−Π)T]=O(t). For a positive block matrix the off-diagonal block is O(√t) when one diagonal trace is O(t) and the other is bounded, by Cauchy–Schwarz on entries (or using a factorization of T). In fixed dimension, T−T'=O(√t). Set

    A' = A + [Ξ(T)−Ξ(T')+t A*A]/2.

The added matrix is Hermitian, and A'+A'*+Ξ(T')=0. Its norm is O(√t), so √Q(A')≤1+O(√t). The generator G' from A',T' differs from (Φ−Id)/t by O(√t) in diamond norm, using the exact equations and finite-dimensional norm equivalence. Scale the pair by the reciprocal of max(1,√Q(A')) to obtain a feasible generator. This proves F(ε)≤t C+O(t^(3/2)).

Conversely take a maximizing pair A,T and write T=Σ |L_b⟩⟨L_b|. The following raw Kraus family has squared sum I+s² A*A:

    K₀^raw=I+sA,    K_b^raw=√s L_b.

Right-multiply all Kraus operators by (I+s² A*A)^(-1/2). This yields a CPTP family Φ_s=Id+sG+O(s²) in diamond norm. The first Kraus term contributes s² Q(A)+O(s³) to the loss, and each jump's rejection amplitude is O(s^(5/2)), since L_b∈N and the normalizer is I+O(s²). Thus e(Φ_s)=s² Q(A)+O(s³). For sufficiently small t, choosing s=t−k t² for a fixed sufficiently large k guarantees e≤t² and gives F(t²)≥Ct−O(t²). This proves both the limit and the stated remainder. If identification is dropped and there is a nonidentity channel of zero loss, F(ε) generally need not tend to zero at all.

## 3. Qubit lower witness with exact coefficient

For the probes |0⟩,|+⟩ with weight 1/2 each use Lin–Li's jump J=[[0,1],[0,1]] and drift

    L=J,    A=diag(0,−1) − i y Y,    Y=[[0,−i],[i,0]],

where y is real. The jump preserves both probe lines and A+A*=−J*J. Although J is not traceless, the standard centering step leaves G and Q(A) unchanged: write J=L₀+αI with L₀ traceless, and move α̅ L₀+|α|² I/2 into A. This adds only line-preserving terms, and an imaginary scalar can be removed if necessary. The unit-input rejection amplitudes of A are y and 1/2−y, giving Q(A)=(y²+(1/2−y)²)/2. The first-order output on |1⟩ is [[1,1−y],[1−y,−1]], with trace norm 2√(1+(1−y)²). Their squared ratio equals

    8 [(1−y)²+1] / [y²+(1/2−y)²].

Write y as the second projective coordinate of a real two-vector with first coordinate 1. The numerator's quadratic-form matrix is [[2,−1],[−1,1]], and the denominator's is [[1/4,−1/2],[−1/2,2]]. The latter is positive definite. The generalized eigenvalues satisfy λ²−13λ+4=0, and the larger eigenvector has nonzero first coordinate (the pure second-coordinate ratio is 1/2, not the maximum). The corresponding ratio is 2√(13+3√17). For a rational witness independent of root arithmetic take y=1/5, which gives squared ratio 1312/13>100. Setting y=0 gives the earlier bound 8; the uncoupled Hamiltonian benchmark is 2√2. This demonstrates why the joint drift and jump optimization matters.

## 4. Same tangent also gives the exact average-infidelity coefficient

The Choi calculation supplies a second readout of the *same* feasible set. Let R(Φ) be Haar-average gate infidelity. The standard Haar second-moment identity (also Lin–Li Eq. 9) gives exactly

    R(Φ) = ( ||B−Tr(B)I/d||_F² + Tr S )/(d+1).

The correction A',T' in section 2 changes this first-order trace objective by O(√t) after dividing by t, and the realizing family from section 2 attains the first-order value Tr T/(d+1). Therefore

    sup_{e(Φ)≤ε} R(Φ)
      = (max_{same feasible A,T} Tr T)/(d+1) · √ε + O(ε^(3/4)).

The coefficient is obtained by a finite convex optimization: a PSD variable supported on N, a linear drift constraint and a quadratic bound, with linear objective. If N=0 the leading square-root coefficient is zero; this does not replace the known linear law in that regime.

For the equally weighted qubit pair this gives **exactly 2**, not just a lower bound. The kernel in traceless matrices is one complex dimensional, spanned by J−I/2: writing a matrix with the first probe as eigenvector makes it upper triangular, and |+⟩ forces its second diagonal entry to equal the sum of the top row. Any PSD T supported there is a nonnegative multiple κ of |J−I/2⟩⟨J−I/2|. Undoing the centering, any drift has the same variance as diag(0,−κ)−i(xX+yY+zZ) up to an invisible imaginary scalar. Direct amplitudes give

    Q(A) = (x²+z²+y²+(κ/2−y)²)/2 ≥ κ²/16.

Equality uses x=z=0 and y=κ/4, so the maximum allowed κ is 4. Since ||J−I/2||_F²=3/2, the maximal trace is 6, giving coefficient 6/3=2. Their single-jump witness with no Hamiltonian correction gives √2 instead. This solves the leading-coefficient optimization for average infidelity in this example, not the full diamond optimization.

## Prior work, replay, and boundaries

[Mayer–Knill](https://arxiv.org/abs/1805.04491) give the exact identification condition and robustness in process fidelity. [Lin–Li §III, §§A.4/A.6 and B.2](https://arxiv.org/html/2611.40682v1) give Kraus variance, examples of dissipative cancellation and sharp results primarily for Haar-average infidelity. The result here is the exact **diamond** coefficient via the full feasible Lindblad cone, including its achievability, and the corresponding optimized square-root coefficient for average infidelity; it does not claim the first square-root exponent or a new jump operator. See also [Watrous](https://johnwatrous.com/wp-content/uploads/TQI.pdf) for Choi matrices and the diamond norm. Targeted source check, not a priority certificate.

Run `node research/physics-counterexamples/zero-gap-tangent.mjs` for exact rational arithmetic on the two-probe family, the characteristic quadratic, and the strict 10 lower bound. The general norm and compactness proof is written, not Lean-checked or externally refereed. Remaining target: evaluate or tightly certify the diamond optimization for explicit probe sets; do not confuse the fixed-input lower witness with that optimization.
