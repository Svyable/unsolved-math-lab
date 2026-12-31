# QN-33: Nuclear-norm bridge and an exact fixed-overlap ancilla gap

## Specification

Use the ideal two-probe tangent G of [QN-31](QN-31-UNEQUAL-WEIGHT-DIAMOND.md), with jump L=X+icY, K=L*L=uI−vZ, u=1+c², v=2c, Hamiltonian H and jump coefficient κ≥0. The all-input diamond coefficient is still open for general unequal weights. This note gives a two-by-two convex dual for the negative-output Rayleigh optimum at prescribed overlap z between the input and testing vector. It then proves a strict ancilla advantage at **every** fixed 0<z<1 for the pure dissipative generator. The fixed-overlap separation does not imply an unconstrained diamond advantage.

## Two-by-two bridge

Choose the phase of the test vector η so its overlap with the unit input ψ is z≥0. Define M=Tr_anc(|ψ⟩⟨η|), so tr M=z. The feasible M are exactly

    tr M=z,   ||M||₁≤1.

Necessity follows by duality: for each system operator F of norm at most 1, |tr(FM)|=|⟨η,(F⊗I)ψ⟩|≤1. Conversely use an SVD M=∑_i s_i |u_i⟩⟨v_i|. For rank two choose p_1,p_2>0 summing to 1 and satisfying ∑ s_i²/p_i=1; the latter expression has minimum (s_1+s_2)²≤1 and grows unboundedly at either endpoint. Choose the input ψ with components √p_i u_i in the two ancillary coordinates and the test η with components s_i v_i/√p_i. They are unit and give M. For rank one use ψ with first component s_1 u_1 and an arbitrary second component of norm √(1−s_1²), while η has first component v_1 and zero second component. M=0 is also attained with disjoint ancillary coordinates. Rank-one M of nuclear norm **exactly one** are the matrices from two unit system vectors without an ancilla.

The negative Rayleigh quotient for this M is

    Re tr(D M) − κ|tr(LM)|²,   D = z(κK+2iH).

Consequently the ancilla optimization is a concave maximization on the displayed convex slice. For z<1 its exact dual value is

    inf_{b,λ∈C} [ κ|b|² + z Re λ + ||D−2κ conj(b)L−conj(λ)I||∞ ].

To see equality without assuming an optimizer is rank one, use a primal maximizer M₀ and put b=tr(LM₀). By the first-order concavity condition, M₀ also maximizes the linearization Re tr[(D−2κ conj(b)L)M] on the same convex slice. Completing the square at M₀ is exact. The linear problem has strict feasibility at M=zI/2 for z<1, so introducing the complex trace multiplier λ has no duality gap and gives the operator norm via trace-norm duality. The dual objective bounds the primal for every b, λ by completing the square. This proves the formula, including κ=0. The full half-diamond norm is the maximum of the fixed-overlap values (including z=1, handled on the primal slice); this uses the one-negative-eigenvalue argument of QN-28 and [Watrous §3.3](https://cs.uwaterloo.ca/~watrous/TQI/).

If an optimal dual residual has a simple top singular value, its trace-norm maximizer is a rank-one unit M, so a system-only pair attains the same fixed-overlap value. Thus repeated top singular values in the dual residual are necessary for a strict fixed-overlap gap. They really do arise; the next result shows why one cannot drop them.

## Exact separation with H=0

Suppose κ>0 and 0<c,z<1. The ancilla optimum is exactly κz(uz+v). The upper bound holds since −Re tr(ZM)≤1 and the jump square is nonpositive in the objective. For attainment set

    P = diag((1−z)/2, (1+z)/2),    M = −ZP.

Then tr M=z, ||M||₁=1, −tr(ZM)=1, and tr(LM)=0. This uses only a two-dimensional ancilla. The dual value is attained with b=0 and real λ=κuz, for which the residual is the scalar multiple −κzvZ with a repeated singular value.

In contrast, attainment by a system-only pair would require rank-one M, equality −Re tr(ZM)=1, and tr(LM)=0. The equality in trace-norm duality forces M=−Z P with P positive semidefinite of trace 1: the matrix −Z M has trace 1 equal to its trace norm, which implies it is positive semidefinite (apply the singular-value expansion and equality in the triangle inequality). The condition tr M=z fixes the two diagonal entries of P above. If P₀₁=a+ib, then tr(LM)=2ca−2ib. Since c>0, this must vanish only at a=b=0. The resulting P has rank two for 0<z<1, a contradiction. The system-only optimization is compact and its maximum is therefore strictly lower.

For example c=z=3/5 and κ=1 give exact half-Rayleigh optimum 756/625, attained by the rank-two overlap matrix diag(−1/5,4/5); no pair of unit system vectors at the same overlap can attain it.

For this same H=0 generator the unconstrained optimum is κk at z=1, also attained by a system-only pair, since z(uz+v) increases to u+v=k. Thus this exact example **falsifies pointwise ancilla removal**, not global system-only optimality. In the unequal-weight case the next honest gate is whether a repeated-singular-value point can dominate after maximizing over z and the calibration budget.

## Checks and scope

Run `node research/physics-counterexamples/fixed-overlap-ancilla.mjs`. The executed replay checks 90,000 exact rational examples each for primal value, strict transverse obstruction, and dual equality. The general rank argument and convex dual are written mathematics, not Lean-certified. This is not a claim about experimental devices or priority.
