# QN-31: Unequal-weight qubit calibration forces a tilted witness

## Result and scope

Fix two distinct nonorthogonal pure qubit probes with overlap (0<c<1), and weights (w,1-w) with (0<w<1). In the ideal survival-loss model of [Lin–Li](https://arxiv.org/html/2611.40682v1) and [QN-23](QN-23-ZERO-GAP-TANGENT.md), let C(c,w) denote the sharp leading coefficient of diamond distance at loss ε. [QN-30](QN-30-FULL-OVERLAP-DIAMOND.md) solves w=1/2. For every unequal weighting:

1. A tilted, unentangled input strictly outperforms the **best generator** tested on the old equal-weight witness e₁. Thus neither a scalar weight penalty nor holding the old witness fixed gives the sharp coefficient.
2. The real-meridian product-input family with Y Hamiltonian reduces exactly to a one-variable maximization (below). The full ancilla-unrestricted coefficient has an exact cubic feasibility reduction, also below. Equality between these two optimizations is **not proved**.

This is an ideal channel statement, not a hardware result, Lean certificate, or priority claim.

## 1. Tangent budget and the fixed-witness ceiling

Use the sum/difference probe basis and notation of [QN-28](QN-28-TWO-PROBE-DIAMOND.md). Put δ=2w−1, s=1−δ², q=1−c², p=c√q, u=1+c², k=(1+c)². All tangents are
```
G(ρ) = κ LρL* + Aρ + ρA*,
L = [[0,1+c],[1−c,0]],   A = −κ L*L/2 − i(hx X+hy Y+hz Z),
κ ≥ 0.
```
The calibration budget, obtained by direct perpendicular-probe rejection, is exactly
```
Q = (hy−δpκ)² + s p²κ² + (√q hz−δ c hx)² + s c²hx² ≤ 1.
```
The real amplitudes are hy ∓ κp, and the imaginary parts up to a common sign are c hx ∓ √q hz. QN-23 supplies both the tangent upper bound and realizability; QN-24 supplies the remainder for each fixed identifying menu.

On e₁ the squared half trace norm is k²κ²+hx²+hy². Minimize over hz, set t=pκ and B=k²/p². The squared optimum is the larger of 1/(s c²) and the largest generalized eigenvalue of diag(B,1) against [[1,−δ],[−δ,1]]. It is the latter:
```
λ₀ = [B+1+√((B−1)²+4δ²B)]/(2s).
```
Indeed it is at least B/s by choosing hy=δt, and B>1/c² as k²>q. For nonzero δ the inequality λ₀>B/s is strict: at t=1 and hy=δ the Rayleigh quotient already equals (B+δ²)/s. The maximizing vector can be chosen t>0 and has hy≠0 by the generalized eigenvalue equations (if t=0 its quotient is only 1). The optimum has hx=hz=0 since the hx block is strictly worse.

## 2. Moving off e₁ wins strictly

Take that maximizing generator. On a pure real Bloch state (x,0,z), x²+z²=1, its half output Bloch increment is
```
(−c²κx+hy z, 0, 2cκ−uκz−hy x).
```
The squared norm of this vector is the squared half trace norm. Near e₁ use z=−√(1−x²). Its derivative at x=0 is 2κ hy(c²−k), nonzero for every unequal weighting. One sign of x therefore beats λ₀ without changing the calibration budget. In particular C(c,w)>2√λ₀>2k/(p√s). No ancillary system is needed for either strict separation.

More explicitly, for each fixed z the Gram matrix of the two real output vectors multiplying κ and hy has diagonal entries a=c⁴(1−z²)+(2c−uz)² and 1, off-diagonal x(z−2c), and determinant (z−c)^4. Against the κ,hy budget matrix its generalized roots have trace numerator and determinant
```
T(z) = a+p²+2|δ|p√(1−z²)|z−2c|,
determinant = (z−c)^4/(p²s).
```
Choose the sign of x to maximize the trace numerator (the determinant is independent of that sign and the larger root increases with the trace). Then the exact squared half coefficient in this restricted family is
```
max[−1≤z≤1] (T(z)+√(T(z)²−4p²s(z−c)^4))/(2p²s).
```
The sign constraint κ≥0 is automatic after simultaneously negating both generator parameters if necessary. At the equal-weight control it returns k²/p² by QN-30.

## 3. Ancillas: exact three-by-three cubic test

For any system density matrix ρ (Bloch ball), take any purification ψ using a qubit ancilla. For each budget-feasible generator form the three columns (V=(ψ,(L⊗I)ψ,(A⊗I)ψ)). Define (B_ho=V^*V); its entries are tr(ρ U_i*U_j) for (U=(I,L,A)), so it needs no explicit purification. With
```
J = [[0,0,1],[0,κ,0],[1,0,0]]
```
the output is VJV*. The nonzero spectrum agrees with that of JBρ, counting multiplicities, by the rectangular determinant identity. Trace is zero; compression to ψ-perp is PSD, so at most one output eigenvalue is negative. Define a=tr((JBρ)²)/2≥0 and b=κ det Bρ≥0. The characteristic polynomial of JBρ is λ³−aλ+b. Thus for any bound D>0 the necessary and sufficient test for C(c,w)≤D is
```
(D/2)^3 − a(D/2) − b ≥ 0
```
for **all** ρ in the closed Bloch ball and all Q≤1 with κ≥0. Indeed the half trace norm is the largest nonnegative root of t³−at−b=0, and for positive t that polynomial is nonnegative precisely at or beyond that root. The diamond variational principle for Hermiticity-preserving maps reduces to pure system–ancilla inputs; these are exhausted by the Bloch ball. See [Watrous, The Theory of Quantum Information, §3.3](https://cs.uwaterloo.ca/~watrous/TQI/). Product inputs give det Bρ=0; mixed inputs do not generally do so.

**Next proof gate:** decide whether some point in the interior of the Bloch ball beats the best boundary point after optimizing Q. The cubic compares the ancilla determinant benefit against the boundary loss in a; one may not drop the determinant or only check e₁.

## Replay

Run `node research/physics-counterexamples/unequal-weight-diamond.mjs`. It rechecks 76,441 exact integer identities for the meridian determinant, characteristic invariants and product controls, including 2,340 entangled controls with positive cubic determinant. The general inequalities and the strict derivative argument are proved above; the finite tests are not a substitute.
