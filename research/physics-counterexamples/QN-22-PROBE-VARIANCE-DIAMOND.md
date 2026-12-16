# QN-22: From probe variance to worst-case quantum disturbance

## Pinned target and scope

Replace QN-21's exact basis-state preservation by weighted survival-loss measurements alone. Let d≥2, let P_j=|ψ_j⟩⟨ψ_j| be finitely many normalized pure probes on C^d with positive weights w_j (not necessarily normalized), and let Φ range over all CPTP maps on that space. A repeatable branch of an instrument with exact projection effect can be restricted to its outcome space to obtain this model; no assertion is made for a drifting or context-dependent instrument. In target coordinates put

    e(Φ) = Σ_j w_j(1−Tr[P_j Φ(P_j)]),
    Q(A) = Σ_j w_j ||(I−P_j)Aψ_j||²,
    F(ε) = sup_{e(Φ)≤ε} ||Φ−Id||⋄.

Assume Q(A)=0 implies A is scalar for arbitrary **complex matrices**, not just Hermitian ones. This holds for a basis and an in-phase superposition on every edge of a connected graph: the basis makes A diagonal and the edge superpositions equate adjacent diagonal entries.

**Sharp law.** With C = max_{H=H*, Tr H=0, Q(H)≤1}(λ_max(H)−λ_min(H)),

    F(ε) = C √ε + O(ε)  as ε↓0.

The constants in O(ε) can depend on the fixed probes and weights. No one-half normalization is used. The proof gaps to close were (1) eliminate dissipation at first order without assuming unitary noise, (2) carry the *same* measured budget to the resulting Hamiltonian, and (3) exhibit a matching channel. All are closed in the written proof below.

## Proof

For every Kraus family (K_a), trace preservation and orthogonal decomposition of each K_a ψ_j give the exact identity e(Φ)=Σ_a Q(K_a). The form is invariant under adding scalars and has a positive minimum μ on the unit Frobenius sphere of traceless complex matrices. Write K_a=α_a I+B_a with α_a=Tr(K_a)/d. Rotate Kraus indices unitarily to put their scalar parts in the first operator. Then Σ_a ||B_a||_F²≤ε/μ. In particular for S=Σ_{a≥1}K_a* K_a we have 0≤S≤(ε/μ)I. Trace preservation gives K_0* K_0=I−S. For sufficiently small ε write K_0=U√(I−S) with U unitary and ||K_0−U||≤||S||=O(ε). Also α_0≥0 can be arranged; Frobenius trace of trace preservation yields α_0²=1−Σ_a||B_a||_F²/d. Thus K_0, and hence U, is within O(√ε) of I in operator norm.

Let 𝒰=Ad_U. The terms with a≥1 have completely bounded trace norm at most Σ_{a≥1}||K_a||²=O(ε), by the trace ideal inequality on every amplification. The difference between the K_0 channel and 𝒰 has diamond norm at most (||K_0||+||U||)||K_0−U||=O(ε), by expanding the two products. In particular Φ=𝒰+O(ε) in diamond norm. Crucially, apply the triangle inequality **before squaring** the vector of weighted rejection amplitudes: since Q(K_0)≤ε and ||K_0−U||=O(ε), we have √Q(U)≤√ε+O(ε).

Take the principal logarithm U=e^{iH}, with Hermitian H=O(√ε) in operator norm, and expand U=I+iH+O(ε). This gives √Q(H)≤√ε+O(ε). Subtracting Tr H/d leaves Q and spectral diameter unchanged. The diamond norm of X↦i[H,X] is exactly diam(H): center H at the midpoint of its extreme eigenvalues for the upper bound on every amplification, and use the equal superposition of the extreme eigenvectors for equality (a two-by-two Hermitian output with eigenvalues ±diam(H)/2). Taylor expansion of Ad_U in diamond norm has error O(||H||²). This proves F(ε)≤C√ε+O(ε).

Compactness produces H with Q(H)=1 and diam(H)=C. The purely coherent adversary Ad_exp(itH) satisfies e=t²+O(|t|³) and diamond error C|t|+O(t²). Taking t=√ε−kε with a sufficiently large fixed k gives e≤ε and the matching lower bound. (The variance is actually even in t, but it is not necessary to use the better remainder.)

## Electrical resistance is the diagonal restriction

On the Hermitian trace-zero space, write Q(H)=⟨H,LH⟩_HS for positive definite real self-adjoint L. The same sharp constant squared is

    C² = max_{u⊥v, ||u||=||v||=1} ⟨P_u−P_v, L⁻¹(P_u−P_v)⟩_HS.

Indeed maximize ⟨P_u−P_v,H⟩ over orthogonal unit vectors to recover diam(H), exchange the two maxima, and optimize the linear functional on the Q-unit ball. If one imposes exact basis preservation then the coherent tangent is diagonal; with edge weights 4c_ij, Q(diag h)=Σ c_ij(h_i−h_j)². It follows directly from the previous formula restricted to diagonal H, or from the Dirichlet principle, that the squared constant is the largest pairwise effective resistance.

Under approximate preservation the diagonal shortcut fails already for a qubit. Give |0⟩,|1⟩ each weight 1 and |+⟩ weight 4 (one edge of conductance 1). For H=xX+yY+zZ, Q=2x²+6y²+4z², so C²=2 whereas the diagonal-only constant squared is 1. The missing direction is X: its rotations preserve the fringe probe exactly but are seen by the basis probes only quadratically.

A general benchmark: for weights normalized to sum to one, C²≥2(d+1). Average Q over Haar conjugations of diag(1,−1,0,…,0): the mean is 2/(d+1) by the two-copy pure-state moment (I+Swap)/(d(d+1)), while the spectral diameter is always 2. For a weighted projective 2-design Q(H)=Tr(H²)/(d+1) on traceless Hermitians, so equality follows from diam(H)²≤2Tr(H²). This is an optimal local *diamond* coefficient in this model, not a statement about sample complexity.

## Why the complex-matrix hypothesis matters

The two probes |0⟩ and |+⟩, equally weighted, have Q(H)=(x²+z²)/2+y² and thus Hamiltonian constant 2√2. They identify the identity channel exactly (the two spanning rays overlap and an isometry fixing them must give them the same environment state). Nevertheless the Kraus family from Lin–Li Appendix B.2,

    K_0 = diag(1,r),    K_1 = √t [[0,1],[0,1]],    r=√(1−2t),

has e=(1−r)²/8. On input |1⟩, its deviation from the ideal output is t[[1,1],[1,−1]], trace norm 2√2 t. The ratio to √e is 4(1+r)→8, strictly above the Hamiltonian prediction. Exact identification and a positive Hermitian gap do *not* by themselves justify the first-order reduction to unitary noise. This uses their published channel, with the diamond-norm comparison computed here; it is not a claimed new channel or an exact optimum for this two-probe menu.

## Prior work and replay

The quadratic-form identity and complex-matrix gap are already in [Lin–Li, Probe Geometry and the Cost of Quantum Gate Certification, §III and Appendices A–B](https://arxiv.org/html/2611.40682v1), with sharp coefficients for Haar-average infidelity, not the objective here. [Mayer–Knill](https://arxiv.org/abs/1805.04491) give exact identification by the overlap graph and fidelity bounds. [Watrous, Theory of Quantum Information](https://johnwatrous.com/wp-content/uploads/TQI.pdf) covers diamond norm and channel representations. The contribution under examination is the sharp local diamond coefficient, its inverse quadratic-form representation, and its relation to electrical resistance; this was a targeted overlap check, not a novelty certificate.

Run `node research/physics-counterexamples/probe-variance-diamond.mjs` for exact verification of the Pauli coefficients and the two-probe witness's normalization and output over rational inputs. The operator-norm argument above is a written proof, not Lean-checked or independently refereed. No experimental or hardware claim. Next gap: under a zero complex-matrix gap but exact identification, characterize the leading coefficient jointly over coherent errors and Kraus directions in ker Q.
