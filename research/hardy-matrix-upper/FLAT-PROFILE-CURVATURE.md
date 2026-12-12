# First curvature tests for the sharp Gaussian Hardy profile

## Result

In the [compact Gaussian Hardy problem](COMPACT-SPECTRUM-REDUCTION.md) with fourth-power coefficient λ=2, **no spectrum with equally weighted positive atoms and no diffuse mass can maximize the limiting objective.** All such ranks ≥3 are locally unstable to splitting two weights. Ranks one and two are excluded globally using the known strict lower witness of [Davis](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/). For general λ≥0, at a no-dust flat profile of rank k≥2, splitting improves the objective when λ>k/(k−1), and inserting an infinitesimal diffuse coordinate improves it when λ<k/(k−1).

This answers only the one-level no-dust case. There is also an important negative result on the proposed method: at a stationary flat profile with positive diffuse mass and at least two equal atoms, pair-splitting curvature is strictly negative. One cannot rule out such profiles with this test alone. The [finite support theorem](FINITE-ATOMIC-MAXIMIZERS.md) does not bound the number of atoms, so the one-atom-plus-dust conjecture is not settled.

## 1. The scalar stationarity function also controls pair-splitting

Use the notation of the finite support theorem: Q(g)^4=S²+λΣ g_i⁴, S=||g||₂², g_i=b_i A(b_i²). At a global optimum, the first-order relation is ∇Q(g)=κ b. More generally the following curvature calculation applies whenever this relation holds, regardless of local or global optimality. Define

    f(x)=S A(x)+λ x A(x)^3,

holding P (hence its induced transform A) and S fixed at this profile while varying the independent argument x. At an atom x=b_i², κ=f(x)/Q(g)^3.

Suppose two atomic coordinates have the same weight x>0, and let v=(e_i−e_j)/√2. Consider b+τv: global rescaling back to the unit sphere does not alter g, so this is a legitimate profile curve. Along it the first variation of P is zero because the changes of the two weights cancel in the logarithmic derivative; every other weight is fixed. The first variation of g is therefore hv with h=A(x)+2x A'(x). These derivatives are justified along this curve: ||D_Z v||/||D_Z b|| is bounded by a constant depending on b_i and b_j, so the first two derivatives of the normalized vector D_Z(b+τv)/||D_Z(b+τv)|| are uniformly bounded for small τ. Pairing against D_Z w for a deterministic Hilbert-vector w then uses E||D_Zw||≤||w||. Equivalently one can differentiate the Laplace formula locally. The constant h is strictly positive, since the Hessian quotient of N in direction v is the expectation of the squared perpendicular component of D_Zv divided by ||D_Zb||; that perpendicular component is nonzero almost surely.

From ⟨g(b+τv),b+τv⟩=N(b+τv), we get ⟨b,g''(0)⟩=−h. Also v is orthogonal to g, and the second derivative of Q on g in direction v is (S+3λx A(x)^2)/Q(g)^3. Thus

    d²/dτ² Q(g(b+τv)) at 0
      = h/Q(g)^3 · [(S+3λx A(x)^2)h−f(x)]
      = [2xh/Q(g)^3] f'(x).

In particular, at any maximizing profile a repeated atom must satisfy f'(x)≤0. This is stronger than the earlier equality f(x)=constant on every atom, which is only a first-order test.

## 2. Exact split-versus-diffuse threshold with no dust

At the flat rank-k profile without dust, x=1/k and P(t)=(1+2xt²)^(-k/2). Every positive atomic coordinate is equal; the gradient alignment above holds automatically (κ is their common positive ratio, and the gradients vanish in all other coordinates). Also S=A(x)^2 and

    −x A'(x)/A(x)=1/(k+2).

The last identity follows by substituting u=√(2x)t and integrating the derivative of u(1+u²)^(-k/2-1) over the positive half-line. Substitution into the curvature test gives

    x f'(x)/A(x)^3 = [λ(k−1)−k]/[k(k+2)].

For k≥2, the displayed sign gives a strict improvement when it is positive. For a diffuse variation use b+τe_*, again applying scale invariance. The original radius R satisfies E[1/R]<∞ at k≥2. Here g_*(τ)=τ E[(R²+τ²)^(-1/2)] and g_i'(0)=0. Moreover g_i''(0)=−b_i E[Z_i²/R³] by dominated convergence, using Z_i²/R³≤(1/x)R^(-1). Consequently g_*'(0)=A(0), ⟨b,g''(0)⟩=−A(0), and the relevant Q Hessian coefficient is S/Q(g)^3 instead of (S+3λx A²)/Q(g)^3. It follows that the second derivative has the sign of S A(0)−f(x). Another integration by parts, this time on u(1+u²)^(-k/2), gives A(0)/A(x)=k/(k−1). The diffuse sign is therefore the sign of k−λ(k−1), exactly opposite to the pair-split sign. The equality case requires further information.

For λ=2 and k≥3, splitting is strict. The λ=2 rank-two flat value is π²/8, and rank one gives 12/π²<π²/8. [Davis](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/) produces matrices strictly better than the proposed rank-two constant. Via the exact normalized-constant identity in the compact reduction, their example proves that M∞>π²/8. Hence neither small flat rank maximizes either. This uses the prior counterexample rather than claiming a new disproof.

## 3. Why the same split test does not rule out flat profiles with dust

Now take k≥2 identical positive weights x and positive diffuse mass s. Write r=s/(2x)>0 and

    I_n=∫₀∞ exp(−r v²)(1+v²)^(-k/2-n) dv,
    m=I_1/I_0,   a=(1−m)/m.

With density proportional to exp(−r v²)(1+v²)^(-k/2-1) on v≥0, a=E[v²]. At stationarity the diffuse coordinate forces f(x)=S A(0), so λ x A(x)^2/S=a. Also −x A'(x)/A(x)=1−I_2/I_1. Two integrations by parts, differentiating v and v³ times the density respectively, give

    (k+2) I_2/I_1 = k+1+2r a,
    2r E[v⁴] = 1−(k−1+2r)a.

Insert these in x f'(x)/(SA(x))=a−(1+3a)(1−I_2/I_1). The result is

    x f'(x)/(S A(x)) = 2r(3a²−E[v⁴])/(k+2).

The sign is strictly negative. Indeed, the Gamma integral for (1+v²)^(-k/2-1) expresses this density as a positive mixture of half-normal densities with rates r+h, h>0. The mixing density, after normalizing the half-normal component, is proportional to h^(k/2)exp(−h)/√(r+h), hence nondegenerate. Conditionally on h, E[v⁴|h]=3 E[v²|h]^2 and E[v²|h]=1/(2(r+h)); strict Jensen proves E[v⁴]>3a². Thus the split test gives a real obstruction to the proposed route: these stationary flat-with-dust profiles are stable against the tested splitting mode. One must compare whole profiles (or another variation), not assume all repeated atoms repel.

## Scope and replay

The underlying target is [Kovalev §6](https://arxiv.org/html/2607.17373v1#S6); the supporting-point identity and finite-support reduction are proved in the linked earlier notes. The profile curvature and no-dust exclusion are written proofs, not Lean-checked or independently refereed. The exact rational replay checks coefficient signs and identities: `node research/hardy-matrix-upper/flat-profile-curvature.mjs`. Remaining proof gap: exclude competing profiles with unequal atoms or multiple flat atoms plus dust, or find a better profile than one atom plus dust.
