# QN-24: Sharp linear remainder and algebraic second term

## Exact claim and source

For the fixed finite positive-weight pure-probe menu, loss e and tangent cone in [QN-23](QN-23-ZERO-GAP-TANGENT.md), assume d≥2 and that zero loss identifies the identity channel. Let F be the worst diamond distance and C the already identified maximal tangent diamond norm. The sharper law is

    F(ε) = C√ε + D ε + o(ε).

Here D is a finite real number. The analogous statement holds for worst Haar-average gate infidelity, with QN-23's own leading coefficient C_R; if C_R=0, the square-root term is absent. For probes and weights with real algebraic coordinates, all these coefficients are real algebraic and can in principle be extracted by real quantifier elimination. Nothing asserts an efficient algorithm or computes D for a specific menu.

The dependency gaps were (i) to make the scaled projection error use the same loss budget as the rejected jump, and (ii) to convert the resulting bounded quotient into a limit. The first is an analytic budget estimate; the second uses real algebraic geometry. The earlier O(ε^(3/4)) bound did not permit existence of a finite D.

## 1. The price of projection is paid out of the measured loss

Use the canonical pair B,S in QN-23. Write t=√ε, A=B/t, T=S/t, and define u=q(T)/t ∈[0,1]. The exact calibration identity gives

    Q(A)+u≤1,    ||A||+Tr T=O(1).

Let Π project onto the traceless complex variance kernel N. With T'=ΠTΠ, the spectral gap on the complement gives Tr[(I−Π)T]=O(tu). The off-diagonal block of a PSD matrix is bounded in Frobenius norm by the square root of the product of its two diagonal traces, by factoring T as a Gram matrix. Thus T−T'=O(√(tu)), for 0<t≤1. This estimate is also valid if the complement is empty, when the difference is zero. Correct A to

    A'=A+[Ξ(T)−Ξ(T')+t A*A]/2    (here A*A means A^*A).

The exact trace equation makes (A',T') a valid cone pair; the correction and scaled generator error each have norm O(√(tu)+t). The triangle inequality for √Q then gives

    √Q(A') ≤ √(1−u) + K(√(tu)+t).

For a cone pair without a preset budget, its objective is at most C√Q(A'): normalize by √Q(A') if positive, and use the trivial zero-variance cone pair proved in QN-23 otherwise. The map to the diamond norm is Lipschitz in these coordinates. It follows with a new constant K that

    ||Φ−Id||⋄/t ≤ C√(1−u)+K√(tu)+Kt
                 ≤ C − (C/2)u + K√(tu)+Kt
                 ≤ C + (K+K²/(2C)) t.

The last line maximizes a quadratic in √u. Also C>0: take a non-scalar self-adjoint H. The pair A=−i(H−Tr(H)I/d), T=0 has nonzero commutator; its variance is positive by the zero-variance cone-pair result, so rescale it to variance one. The CPTP lower construction in QN-23 already gives F(t²)≥Ct−O(t²). This proves the O(ε) remainder.

More is true for a maximizing channel: combining its lower bound with the second line above yields u=O(t). One explicit deduction uses K√(tu)≤Cu/4+(K²/C)t. In original coordinates,

    q(S)=t²u=O(t³),
    ||ΠS(I−Π)||=O(t²).

The same localization holds for any channel reaching Ct−O(t²), with a constant depending on that tolerance. In other words the non-kernel portion of the rejection budget is already smaller than the total allowed loss by one factor of √ε. This is a necessary condition for an optimizer, not an ansatz or a restriction on channel access.

For Haar-average infidelity the exact formula from QN-23 is

    R(Φ)/t=(Tr T+t ||A−Tr(A)I/d||_F²)/(d+1).

If C_R>0, apply the same comparison to the tangent objective Tr(T')/(d+1), which is linear and Lipschitz in a fixed finite dimension, and use the same attainable lower error O(t²). If C_R=0, every cone pair has Tr(T')=0, so the constructed T' is zero, and Tr T=O(tu)=O(t) by the gap estimate on its diagonal complement. This proves R(Φ)=O(t²) even though the division by C_R used above is unavailable.

## 2. The second term exists, by a real-algebraic bridge

Write all complex matrices as pairs of real matrices. Complete positivity of Φ is positivity of its Hermitian Choi matrix, trace preservation is a linear constraint, and e is linear in its entries. The Choi matrices of channels are compact, and the feasible sets are always nonempty here because they contain Id. Haar infidelity is another linear functional on this set (one may use the Choi trace formula in QN-23). For the diamond distance use [Watrous's finite-dimensional diamond-norm representation](https://arxiv.org/abs/0901.4709), equivalently for the Hermiticity-preserving difference optimize the trace norm of (Φ−Id)⊗Id_d on a density matrix. Ancilla dimension d suffices. This trace norm of a Hermitian output X is itself max Tr(HX) over Hermitian −I≤H≤I, by spectral decomposition. Density matrices and H in that interval are compact semialgebraic sets: all positivity constraints admit polynomial formulations by principal minors. Thus each value function is a maximum of a polynomial in the entries on a compact semialgebraic set, with parameter ε in one constraint.

For example, its graph can be defined by existence of feasible entries giving the declared value and a universal assertion that every other feasible choice gives at most that value. Tarski–Seidenberg eliminates these quantifiers. The one-variable monotonicity theorem then gives a finite limit for the bounded semialgebraic function

    t ↦ [F(t²)−C t]/t²,    0<t≪1.

This is D. The same argument applies to the Haar function including C_R=0. No analyticity or differentiability of a maximizing channel is required. Indeed the curve is locally algebraic and has a convergent one-sided Puiseux expansion; the budget estimate specifically rules out any term between ε^(1/2) and ε in this expansion.

If the input data are real algebraic, the graph above can be defined over the real algebraic numbers. The limits defining C and D, written with the usual positive epsilon and delta quantifiers, remain first-order formulas over that field. Each singles out a unique real constant. Effective quantifier elimination consequently yields isolations of both coefficients by polynomial conditions over the input field. It does not give a practical procedure in large dimensions, nor does the argument promote float evaluations to exact constants.

## 3. Verification and remaining target

[Lin–Li III and Appendix A](https://arxiv.org/html/2611.40682v1) supply the variance and broader square-root setting. [Coste, An Introduction to Semialgebraic Geometry](https://arxiv.org/abs/2611.31550) supplies quantifier elimination and one-variable semialgebraic facts. This note uses the sharper shared-budget estimate and applies semialgebraic optimization to the exact worst-channel problem. It makes no historical-priority claim.

Replay the isolated budget inequality using `node research/physics-counterexamples/sharp-remainder-budget.mjs`. The exact rational tests do not prove the general matrix or real-algebraic argument; those are written above, not Lean-checked. The full tangent diamond coefficient for the nonorthogonal two-probe qubit remains open here. A focused next step is to eliminate the pure input and two-probe tangent variables in low dimension or derive a small dual certificate. This result concerns an ideal finite-dimensional channel calibration model, not hardware or statistical sampling.
