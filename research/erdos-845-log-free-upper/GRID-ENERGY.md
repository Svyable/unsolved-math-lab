# Finite integer grid energy and persistence

The upper proof in PROOF.md is a written argument, not a kernel-certified sharp upper bound. This module isolates its local analytic obligation without using integrals, rational divisions, or probability theory. It is a new candidate until the dedicated CI step passes.

For a block x=(x_1,...,x_m) of descending integer height numerators, define S=sum x_i, Q=sum x_i², J=sum_{i=1}^{m-1}(x_i-x_{i+1})², A=mQ-S². Then

    m J <= 2 A.

Proof: A equals the sum over unordered pairs (x_i-x_j)². Let endpoints a=x_1,b=x_m. For every intermediate x, 2[(a-x)²+(x-b)²]=(a-b)²+(a+b-2x)². Thus A >= (m/2)(a-b)². Monotonicity gives J <= (a-b)² by summing nonnegative jumps and squaring. Empty and singleton lists have zero energy loss. The inequality is sharp on [1,0]; without monotonicity [0,1,0] fails.

For equal-length blocks and common height denominator D>0, one averaging transition groups m old cells of width w and emits two cells of width mw/2, each with integer numerator S over the new denominator mD. For a list of equal-size descending blocks, the actual integer groupDuplicate map emits the block sum twice. The old energy is (w/D²) times the sum of squares of the flattened list; the new energy is (w/(2mD²)) times the sum of squares of the output list. The proved target is

    m*J_total <= 2m*Q_old - Q_output.

Multiplication by w/(2mD²) yields E_old-E_new >= (w/2) sum of squared actual internal jumps. All signs and factors of 2 are explicit; the integer theorem is more general than probability densities.

For adjacent blocks L ending at a and R starting at b, both descending and of size m, sum(L)>=m*a and sum(R)<=m*b. Thus sum(L)-sum(R)>=m*(a-b), which after division by mD is precisely persistence of the boundary at the shared block edge. The Lean candidate actual_boundary_persistence covers singletons too. Without monotonicity [0,10] next to [0,0] violates persistence.

The current theorem assumes an actual equal-length list of blocks, not an abstract energy certificate. Remaining bridge: construct the block decomposition from the reverse threshold distribution, zero-pad its final block, prove nonnegative descending heights preserved under groupDuplicate, index the boundaries at physical mesh positions, and connect to the first-active charge assignment. Then discharge the global weighted budget and time-halving induction.

Independent local Python, normal and -O: 12,869 descending blocks (including signed heights), 1,896 ordered block boundaries, 19,489 aggregate two-block transitions, sharp half-constant fixture and two falsifiers. These tests were executed locally; Lean is not installed locally, and the full exact-head CI is separate.
