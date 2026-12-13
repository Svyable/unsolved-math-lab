# A two-weight theorem for the sharp Gaussian Hardy optimum

## Result

In the compact profile formulation of [Kovalev §6](https://arxiv.org/html/2607.17373v1#S6), with objective (Q(g)^4=S^2+2\sum_i g_i^4), **every global maximizer is either the known unique one-spike-plus-dust candidate, or has exactly one smaller positive weight and a block of equal larger weights, with optional dust.** There cannot be three distinct positive weights, and the lower weight cannot be repeated. This leaves one integer multiplicity and at most two continuous parameters; it does not decide which profile wins. The [Davis counterexample](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/) is used only to exclude the rank-one/no-dust endpoint, not as a priority claim.

The proof compares the Gaussian Stieltjes transform with a scaled order-three Fuss–Catalan law. A crossing bound for the two densities transfers to a multiplicity bound on the stationary equation. This is stronger than the previous finite-support theorem, which gave no bound on the number of distinct weights.

## 1. Reduce maximizers to stationary roots

Use [the finite-support theorem](FINITE-ATOMIC-MAXIMIZERS.md) and its notation. Write the finitely many positive weights as β_i, dust as s, S=||g||², and

    A(x) = ∫₀∞ (1+xu)^(-1) dμ(u),
    dμ/du = const · u^(-1/2) exp(−su/2) Π_i(1+β_i u)^(-1/2).

At a maximizer, f(x)=S A(x)+λ x A(x)^3 takes the same value C at each positive weight (λ=2 here). If s>0, then C=S A(0). If s=0 and there are at least two atoms, A(0) is finite and C≥S A(0). For the latter, add a new diffuse coordinate τ, holding the old coordinates fixed and using scale invariance. Its g derivative at zero is A(0); the other coordinates have derivative zero. Euler’s identity gives ⟨b,g''(0)⟩=−A(0), while the Q-Hessian in the diffuse direction is S/Q³. Thus the objective Q has second derivative A(0)[S A(0)−C]/Q³. This expansion only needs E[1/R]<∞, since Z_i²/R³≤1/(β_i R), and the diffuse coordinate is τ E[(R²+τ²)^(-1/2)]=τ A(0)+o(τ). The no-dust rank-one endpoint is already ruled out in [the earlier curvature note](FLAT-PROFILE-CURVATURE.md).

Set m=C/S≥A(0) and α=λ m²/S>0. Let ρ be the probability law of order-three Fuss–Catalan numbers (the s=2 case in [Penson–Życzkowski](https://journals.aps.org/pre/abstract/10.1103/PhysRevE.83.061118)). Its transform B(x)=∫(1+xv)^(-1)dρ(v) satisfies B+ x B³=1 for x≥0. The reference transform A_ref(x)=m B(α x) satisfies S A_ref+λ x A_ref³=C. Monotonicity of the cubic in its positive argument gives identical signs and root multiplicities for f−C and A−A_ref: the former equals the latter times S+λ x(A²+A A_ref+A_ref²)>0.

## 2. A universal bound on density crossings

The reference measure has mass m and is the pushforward of mρ by u=αv. Parameterize v=t³/(1+t), 0<t<3. Its density satisfies

    sqrt(v) dρ/dv = sqrt((3−t)/t)/(2π),    0<v<27/4.

For example, write zG(z)=Y for the Stieltjes boundary value of ρ. Then Y³−zY+z=0. At z=v the real root is −t, and the conjugate pair has imaginary magnitude sqrt(t²(3−t)/(t+1))/2, giving the formula by Stieltjes inversion. The transform chosen at positive x is the unique positive root of B+xB³=1.

Write T(t)=3(1+t)/[(3−t)(2t+3)] and view T as a function of u=αt³/(1+t). If R is the true density divided by the reference density in its open support, differentiation gives

    2u (log R)' = T−q,    q(u)=s u+Σ_i β_i u/(1+β_i u).

The derivatives in what follows are with respect to u. The shape estimates are scale-independent. The exact rational certificate below proves

    0<t≤6/5:       u T' < T(1−T);
    6/5≤t≤13/10:   2/3 < T < 3/4,   u T'<1/3,   u² T''>−1/12;
    13/10≤t<3:     T''>0.

For a_i=β_i u/(1+β_i u), direct differentiation gives u q'=q−Σa_i²≥q(1−q) and −u²q''=2Σa_i²(1−a_i)≥2(1−q)(q−u q') where q≤1. Put D=T−q.

- In the early region, every zero of D has strictly negative derivative: substitute q=T into the first inequality for q'. There is at most one downward crossing and no upward crossing there.
- In the middle, once D crosses upward at u₀, it stays positive through the end of the region. Indeed q is increasing and q(u₀)=T(u₀)>2/3. At any subsequent critical point with D≥0, q≤T<3/4 and u q'=u T'<1/3. There D has u²D''>−1/12+2(1/4)(1/3)>0. The same computation applies to a critical point at u₀ itself, so an upward crossing cannot start with derivative zero (that would make a strict local minimum). A first vanishing of D' after an upward crossing while D≥0 would be approached with D'>0, forcing D''≤0, a contradiction.
- In the late region D is strictly convex because q is concave. If an upward crossing already occurred in the middle then D and D' are positive entering the late region. If it did not, strict convexity allows at most a downward crossing followed by an upward crossing there, or only an upward crossing if D enters negative.

Thus the signs of D, apart from isolated zeroes, can only follow +,−,+, with some intervals possibly absent. The endpoint signs are positive by q(0)=0 and T→∞. The ratio R starts at 0 (true density is proportional to u^(-1/2) at zero versus u^(-2/3) for the reference) and tends to ∞ at the upper support edge. It increases, then possibly decreases, then increases. The signed density of ν=μ−m(pushforward ρ) has at most three sign changes, in order −,+,−,+, since outside the reference support the true density is positive.

## 3. Transfer crossings to stationary roots, including multiplicity

A signed density with at most j sign changes at distinct positive points c_l cannot annihilate all rational functions p(u)/D₀(u) of numerator degree at most j when D₀ is strictly positive on its support and the test functions are integrable: choose p a signed product of (u−c_l). Its pairing has fixed strict sign on a set of positive measure.

If A−A_ref has n positive roots counted with multiplicity, its vanishing derivatives at those roots say that ν annihilates the functions u^k/(1+x_i u)^{k+1}, for 0≤k<the chosen multiplicity at x_i. With D₀=Π(1+x_i u)^{multiplicity}, partial fractions give exactly all numerators of degree ≤n−1 over D₀. Indeed the functions at each pole have successive orders 1,…,multiplicity, with nonzero leading coefficients there. If A(0)=m, ν also annihilates 1, extending the span to numerator degree n. Everything used is bounded on u≥0 and ν has finite mass. Thus there are at most 3 positive zeros counted with multiplicity, or at most 2 when the masses match.

When A(0)<m, the transform difference starts strictly negative and is also negative for large x: the actual density is bounded by a constant times u^(-1/2), giving A(x)=O(x^(-1/2)), whereas the model decays more slowly, with A_ref(x)~m(αx)^(-1/3), from the cubic. The transform difference is real analytic on x>0 (differentiate under the integral or use a geometric series locally). With negative signs at both ends, the total root multiplicity is even, hence at most two here as well.

If two distinct positive weights occur, both are simple roots. The sign for large x is negative, so at the smaller root f' is strictly positive, while at the larger one it is negative. By [the exact pair-splitting curvature identity](FLAT-PROFILE-CURVATURE.md), a repeated weight at a maximum must have f'≤0. Thus the smaller weight occurs exactly once. The one-level possibilities were already eliminated except for the [unique one-spike-with-dust candidate](ONE-SPIKE-STATIONARITY.md).

## Exact checks and scope

Run `node research/hardy-matrix-upper/two-weight-crossing.mjs`. It expands six rational inequalities in section 2 using exact BigInt coefficients. For each closed parameter interval [a/d,b/d], with upper endpoint 3 excluded in the convexity statement, the polynomial numerator after substituting t=(a+b y)/(d(1+y)) and clearing the positive denominator has all strictly positive coefficients. This certifies the required signs, including the finite endpoints by evaluation or the leading coefficient. Denominators in the inequalities are products of positive quantities on 0<t<3. The analytic argument is written, not Lean-verified. The critical outstanding task is to compare the two-weight family globally against the one-spike solution; no sharp numerical constant, finite-dimensional attainment, or novelty is claimed.
