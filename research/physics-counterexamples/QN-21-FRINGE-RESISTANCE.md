# QN-21: Effective resistance controls hidden disturbance in a repeatable filter

**Bridge.** The worst-case diamond error of a basis-preserving instrument can be governed by an electrical network whose edges are the calibrated interference pairs. Crucially, the *same* in-phase data give a sharp square-root law if coherent phase is allowed, but a sharp linear law if the Gram matrix is known to be real. This is a statement about fixed finite-dimensional quantum instruments, not hardware or arbitrary context-dependent faults.

## Specification

Consider one outcome of a fixed repeatable instrument with exact outcome effect P, an orthogonal projection. Assume that the instrument exactly preserves each basis pure state of ran P, for a specified orthonormal basis e₁,…,e_d. These assumptions do not say that superpositions are fixed. Run a calibrated in-phase fringe test on an edge ij by preparing and reading out (e_i+e_j)/√2 within the outcome subspace. The preparation, readout, outcome effect and basis-state calibration are taken as exact here. Write δ_ij = 1 minus the probability of accepting the in-phase readout after this outcome. Allow a weighted total budget ε with

    E = 4 Σ_{ij} w_ij δ_ij ≤ ε,

with one term per undirected edge, positive conductances w_ij, and a connected graph. Let R be the largest pairwise effective resistance, using the energy Σ w_ij(h_i−h_j)². Let F(ε) be the supremal diamond distance from the ideal branch ρ↦PρP over this class; let F_real restrict to real Gram matrices in the calibrated basis. No factor of one half is built into diamond distance. Then for 0≤√(Rε)≤π,

    2 sin(√(Rε)/2) ≤ F(ε) ≤ min{2, √(Rε) + 2Rε},
    1 − cos(√(Rε)) ≤ F_real(ε) ≤ min{2, Rε/2}.

Thus for connected graphs with at least two vertices, F(ε)/√ε tends to √R, and F_real(ε)/ε tends to R/2. Both constants are sharp on every such graph. One vertex needs no calibration. If the graph is disconnected, both suprema are 2 even for zero budget. In rank two with one edge of weight one, the exact complex answer is min{2,√ε}; the exact real answer is min{2,ε/2}. For example, the path, star and complete graph with d≥3 and unit weights have respective R equal to d−1, 2 and 2/d; moving tests from a path to a star can help even with the same number of pair tests. This comparison is for the declared weighted error budget, not a statistical sample-complexity result.

## Proof

### 1. Pass from instruments to Gram matrices

With Kraus operators K_a, the exact effect gives Σ K_a* K_a=P and hence K_a=K_aP. Repeatability confines their images to ran P. For each basis projector e_i e_i*, the output is pure and identical; positivity of the decomposition into outer products K_a e_i (K_a e_i)* forces K_a e_i to be proportional to e_i for every a. Thus the branch on ran P is Schur multiplication by a positive semidefinite Gram matrix G with diagonal 1. Choose complex unit vectors v_i with G_ij=⟨v_i,v_j⟩ (inner product linear in its second argument); conversely every such Gram matrix gives diagonal Kraus operators (use conjugate components in this convention). In-phase readout has probability (1+Re G_ij)/2, so E=Σ w_ij||v_i−v_j||². Precomposition with compression P does not alter the ideal-versus-actual diamond distance: compression is completely trace-norm contractive and inputs entirely within ran P are allowed.

### 2. Pass from diamond distance to a scalar simplex

For a difference of channels the maximum can be taken over pure inputs with an ancilla ([Watrous, Theorem 3.55](https://johnwatrous.com/wp-content/uploads/TQI.pdf)). Write such an input as Σ_i √p_i e_i ⊗ a_i with unit a_i on nonzero coordinates. The vectors e_i ⊗ a_i are orthonormal even if the a_i are not. On their span the output difference is represented by D_p(J−G)D_p, where J is all ones and D_p=diag(√p_i). This yields the exact maximum of its trace norm over p in the simplex and shows that no ancilla is needed (all a_i may be the same).

For a real G, J−G is entrywise nonnegative. The matrix in the last paragraph has trace zero and at most one positive eigenvalue: it is rank-one positive semidefinite minus positive semidefinite. Its trace norm is twice its largest eigenvalue, including the zero case. In the Rayleigh quotient replace coordinates of a unit vector by their magnitudes because entries are nonnegative. After substitution x_i=√p_i |a_i'| for the Rayleigh test vector a', Σ x_i≤1 by Cauchy–Schwarz. Conversely every x in the simplex is obtained with p_i=x_i and |a_i'|=√x_i. If needed, scale a nonzero subprobability vector to mass one, which does not decrease a nonnegative quadratic form. Consequently the **exact real-Gram diamond distance** is

    max_p Σ_ij p_i p_j ||v_i−v_j||² = 2 max_p Var_p(v).

Use a real Gram representation here. For any real scalar h, Var_p(h)≤(max h−min h)²/4≤R E(h)/4, where E(h)=Σ w_ij(h_i−h_j)². The variance estimate follows by bounding the squared deviation from the midpoint of the range. The second inequality is the Dirichlet characterization of effective resistance; see [Lyons–Peres, Chapter 2](https://rdlyons.pages.iu.edu/prbtree/). Sum coordinatewise for real v; this gives the real upper bound. Merely bounding each entry and summing would lose the sharp constant.

### 3. Separate first-order phase from second-order disturbance

Anchor at any vertex o, put e_i'=v_i−v_o, d_i=||e_i'||², and f_i=Im ⟨v_o,e_i'⟩. Unit lengths give Re ⟨v_o,e_i'⟩=−d_i/2 and

    G_ij−1 = i(f_j−f_i) − (d_i+d_j)/2 + ⟨e_i',e_j'⟩.

Coordinatewise resistance bounds give d_i≤RE and E(f)≤E by real Cauchy–Schwarz. After compression by D_p, the imaginary first term has trace norm exactly 2 sd_p(f): the underlying real skew part is abᵀ−baᵀ, with a_i=√p_i, b_i=√p_i f_i, and its only possible nonzero singular values are both sqrt(||b||²−(a·b)²). Hence its trace norm is at most osc(f)≤√(RE). The next term is the sum of two rank-one matrices and has trace norm at most max d_i≤RE. The last term is positive semidefinite with trace Σ p_i d_i≤RE. Taking the trace-norm triangle inequality proves the complex upper bound.

### 4. Sharpness is a voltage profile

Select endpoints attaining R and a real voltage h with E(h)=1 and a difference √R between those endpoints. Such h is obtained by minimizing the Dirichlet energy at fixed endpoint values and then scaling. For complex scalar v_i=exp(i√ε h_i), the measured energy is ≤ε because every squared chord is at most the angle difference squared. The balanced two-endpoint input has trace-norm disturbance |1−G_st|=2 sin(√(Rε)/2) on the stated interval. For real planar v_i=(cos(√ε h_i),sin(√ε h_i)), the same energy estimate holds and the endpoint disturbance is 1−cos(√(Rε)). This gets both leading constants. For a disconnected graph assign real scalar +1 to one component and −1 to another, obtaining exact energy zero and endpoint distance two. In rank two the simplex trace norm is 2√(p(1−p))|1−G_12|, maximized at p=1/2. The complex optimum at fixed Re G_12 is on the unit circle; the real case is immediate.

## Operational consequence and boundaries

On the rank-two sector of the [Glennie protocol](https://github.com/lukehutch/gr-qc/blob/03addc805fe08255f4f100843e837d25ed42f249/06_octonionic_reality/octonionic_reality_full.tex#L1460-L1510), an in-phase readout deficit δ allows a worst-case channel error **2√δ**, not 2δ unless the Gram coefficient is real. A quadrature readout recovers the missing imaginary part; for reconstructed g the exact error is |1−g|. The previous [phase witness](QN-20-GLENNIE-PHASE-KICK.md) is within this model. Because the error map is trace-annihilating and all subsequent fixed effects pulled back through trace-nonincreasing CP maps lie between 0 and I, a telescoping probability-error bound for a fixed sequence is at most half the sum of the per-filter diamond errors as long as other operations are contractive. This supplies one route to a per-term calibration premise; it does not replace the paper's diagnostics or test arbitrary deviations from our assumptions. In particular, the real-Gram hypothesis is not inferable from in-phase fringes alone.

**Prior art boundary.** Schur channel parametrization and diamond-norm duality are standard; see [Harris et al.](https://arxiv.org/abs/1807.06491) and Watrous above. [Mayer–Knill](https://arxiv.org/abs/1805.04491) connects a nonorthogonality graph to process fidelity for general channels. Its graph and guarantee differ from the selected fringe graph and worst-case diamond coefficients here. The claim here is the explicit graph-to-channel reduction, not invention of Schur multipliers, effective resistance, connected calibration or channel discrimination. Searches were targeted, not an exhaustive priority check.

**Verification.** Written proof above. Run `node research/physics-counterexamples/fringe-resistance.mjs`: exact rational grounded-Laplacian solutions verify all pair resistances and the chosen maximizing voltages for paths, stars, complete graphs and a weighted cycle; 16 rational-circle calibrations check the endpoint separation and approach to the sharp ratio without floating point. These are independent checks of the witness arithmetic, not a substitute for the norm proof. No Lean proof, external review, or hardware claim. The next substantive gap is the stability cost of replacing exact basis-state preservation by approximate basis-state measurements.
