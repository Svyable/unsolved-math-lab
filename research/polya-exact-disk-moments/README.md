# Continuous disk-moment bridge for eccentric Neumann Pólya

This is an additive research continuation of [#217](https://github.com/Svyable/unsolved-math-lab/pull/217), pinned at `92efa237a8f4d38b6b50c854e1cf36080a6016e0`. The target domain is the unit open disk with the closed radius-r disk centered at real d removed, for r>0 and |d|+r<1. No all-index planar Neumann spectral theorem is claimed.

## Actual Lebesgue integrals, not quadrature

For the complex-coordinate monomial `z^i * conjugate(z)^j`, the integral over the disk centered at c with radius R≥0 is

$
\pi\sum_{t=0}^{\min(i,j)} {i\choose t}{j\choose t}
 c^{i+j-2t}\frac{R^{2t+2}}{t+1}.
$

[PolyaDiskMoments.lean](../../formalization/lean/PolyaDiskMoments.lean) proves this formula by Mathlib's polar-coordinate Jacobian, exact full-circle complex exponential integration, the radial power antiderivative and translation invariance of Lebesgue measure. Integrability is proved on compact closed disks; the off-diagonal control `linearFirst` is πcR² (not identically zero).

[PolyaGramMoments.lean](../../formalization/lean/PolyaGramMoments.lean) proves the normalization in the [archived strip calculation](../eccentric-polya/STRIPS.md) and identifies its *actual* natural-number checker. With q=200000 and unit=den·q^70, i+j≤68, c>0, the signed result stored as natural fields p,n satisfies

$
\text{unit}\left(\int_{B(0,1)}z^i\bar z^j -
 \int_{B(c/q,r/q)} z^i\bar z^j\right)=\pi(p-n).
$

Here (p,n) is exactly `EccentricPolya.Trial.moment i j c r`. Each recurrence quotient is exact: the consecutive integer summands obey the checked ratio by binomial identities and divisibility of den. The zero-center witness records why c>0 is necessary for this implementation (the radius-q diagonal hole moment is nonzero while the recurrence's negative field is zero). The parent cell validity does force c>0.

## Concrete nested forms and a real trial

[PolyaDiskForms.lean](../../formalization/lean/PolyaDiskForms.lean) constructs the parent `Analytic.Disks` on real two-coordinate polynomials. It proves that the partial derivatives are derivatives along actual coordinate lines, and identifies the scaled mass and energy as genuine disk integrals. `actualNested` discharges both `Nested mass` and `Nested energy` in the parent's `variational`/ `through300` contracts. The two remaining matrix row identities require the exact parity basis realization and the gradient-product coefficient calculation; those are not replaced by assumptions about integral values.

[PolyaTransverseTrial.lean](../../formalization/lean/PolyaTransverseTrial.lean) uses the null boundary circle to handle the *closed* inner hole. It proves the exact area V=π(1−r²), transverse mean zero, and transverse quadratic mass Y=π(1−r⁴)/4 on the actual domain. For each nonzero (a,b), the trial a+b·Im(z) has coordinate derivatives 0,b and

$
4(a^2 V+b^2 Y)-(1-r^2)b^2 V
=4a^2 V+2\pi r^2(1-r^2)b^2>0.
$

This is strict for arbitrary eccentricity with positive clearance. `transverseFirstIndex` composes it with the existing escape-by-dimension lemma; the single remaining premise is the orthogonality-to-first-mode estimate on these actual integrals. It does not construct the Neumann spectral projection.

## Donor and remaining analytic wall

The Apache-2.0 [He–Tang–Wang development](https://github.com/QuanyuTang-alt/neumann-polya-high-dimensional-lipschitz/tree/c73533c791b258cb0515a394a20834ee372c51f8) supplies real/complex Sobolev graph, weak Neumann operator, eigenbasis and multiplicity, and variational characterization. In particular its verified `Solution.lean` theorem `NeumannPolya.spectrum` is valid in all dimensions d≥2 on bounded connected nonempty Lipschitz domains, whereas the sharp Pólya estimate is only in sufficiently high dimension. The donor’s `NeumannProduct.H1Graph.ofLipschitz` provides a plausible route for polynomial restrictions by clamping the real plane coordinates outside an enclosing square. Its complex variational theorem `variationalLevel_lt_of_positive_subspace` realizes the strict finite-dimensional argument. The donor uses Lean 4.36; the parent uses 4.33.1. No donor code is copied, and no donor dependency or planar spectral claim is imported here. Credit Xiang He, Quanyu Tang, Zuoqin Wang, and their formalization collaborators for the spectral infrastructure.

Remaining: prove the geometry is admissible in the donor vocabulary, construct the polynomial-to-Sobolev weak-derivative and exact mass/energy adapters, complete the parity/gradient row correspondence, and supply the disk counting law, angular and split/bracketing premises. A radius-independent effective high-index cutoff is not supplied by this branch. The whole planar conjecture remains open here.

## Checks

The dedicated exact-head workflow compiles the four new modules against the unchanged parent Mathlib pin, warning-fatal, prints each named endpoint's axioms, and runs independent leanchecker module replays. It compiles the actual parent Gram, Sound, Tiles and Bridge modules as dependencies. No full spectral conclusion or new mathematical priority is claimed.
