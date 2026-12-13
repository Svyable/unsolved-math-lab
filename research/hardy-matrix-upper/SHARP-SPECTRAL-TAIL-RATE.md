# Sharp rate for replacing a Gaussian spectral tail by its mean

## Result and gap addressed

Use the exact profile objective V∞ in [the compact Gaussian reduction](COMPACT-SPECTRUM-REDUCTION.md) of [Kovalev's sharp lower Hardy matrix constant](https://arxiv.org/html/2607.17373v1#S6). Retain the largest k atomic weights β_i and replace the rest by diffuse mass. Write β' for the resulting profile and η=max_{i>k} β_i. There is an absolute constant C such that, for 0<η≤1,

    |V∞(β)−V∞(β')| ≤ C η log(4/η).

This order cannot be improved uniformly, even when retaining one atom and dropping just one. Thus the finite-atom bracket in the compact reduction has order O(log(k+2)/(k+1)), instead of O((k+1)^(-1/5)). It is a rate for this particular spectral replacement, not a lower bound on the convergence error of the optimizing finite-atom bracket. The global optimizer and sharp Hardy constant are still unknown.

Previously the estimate compared the entire gradient in Hilbert norm; low-weight directions gave a poor bound. The decisive step is to compare **squared gradient mass** on the retained and discarded coordinates separately. The required gaps were a uniform retained-sector integrand bound, aggregate control on the remaining coordinates, and a two-coordinate boundary check showing sharpness.

## Notation and estimates

Set δ=Σ_{i>k}β_i, m=s+δ, T=η^(-1/2); then m≥δ≥η. Expand the new dust coordinate along the isometric direction (√β_{k+1},√β_{k+2},…,√s)/√m. Call the old and expanded new gradients g and g'. Let H(t)=Π_{i≤k}(1+2β_i t²)^(-1/2) and D(t)=exp(−s t²)Π_{i>k}(1+2β_i t²)^(-1/2), so P=HD and P'=H exp(−m t²). In this note P' denotes the replacement, not a derivative. In the coordinate integrals, retained components have w_i(t)=√β_i/(1+2β_i t²); tail old/new vectors w,w' satisfy ||w||,||w'||≤√m and ||w−w'||≤2ηt²√m. The whole gradient is (2/√π) times the integral of P w, with the respective integrands in each block. We use ∥g∥₂,∥g'∥₂≤1.

The inequalities for the products are

    D ≤ (1+2ηt²)^(-m/(2η)),       D ≤ (1+2mt²)^(-1/2),
    0 ≤ P−P' ≤ ηδ t⁴ P.

The first follows from concavity of log(1+x) between 0 and 2ηt², also bounding the dust exponent by the same denominator. The second uses the first-order term in the product including exp(2s t²). The third follows from x−log(1+x)≤x²/2 and Σ_tail β_i²≤ηδ. On [0,T] we may use D≤exp(−m t²/3), from log(1+x)≥x/3 for 0≤x≤2. For x≥1, 1+2x²≥3x.

**Retained-sector bound.** If the retained mass is at least 1/2, uniformly for t>0,

    H(t) Σ_{i≤k} β_i/(1+2β_i t²) ≤ C min(1,t^(-3)).

For proof put x_i=2β_i t², X=Σx_i, a_i=x_i/(1+x_i). For every group G, its partial product H_G≤exp(−Σ_G a_i/2) since log(1+x)≥x/(1+x), and H_G≤(1+Σ_G x_i)^(-1/2). If a largest x_i≥X/2, take its factor outside and use H_rest Σ_rest a_i≤2/e, and a_i≤1. Otherwise divide indices into two groups each of mass at least X/4 (greedily cross X/4 with one term at most X/2). In each summand HΣ_G a_i use the mass bound on the other group and the exponential bound on the named group. Thus HΣa_i≤C/(1+X)^(1/2). Divide by 2t² and use X≥t² for t≥1; the small-t bound is immediate. Independently, every atomic g_i, and every retained g'_i, is ≤C√β_i log(4/β_i): use P,P'≤min(1,1/t) and split its Laplace integral at 1 and β_i^(-1/2).

## Proof of the upper rate

First suppose m≤1/2. Every retained g_i≥g'_i (the Laplace factors are ordered), with β_i≥η for a nonempty retained list. Therefore

    Σ_head |g_i²−g'_i²|
    ≤ C log(4/η) ∫₀^∞ (P−P') Σ_head β_i/(1+2β_i t²) dt
    ≤ C η log(4/η).

For the last line, up to T use the retained-sector bound and ηδ t⁴ exp(−mt²/3), whose product is bounded by Cηδ t exp(−mt²/3); its integral is O(ηδ/m)=O(η). Beyond T simply integrate Ct^(-3), giving O(η). Similarly the retained fourth-power sum differs by at most twice the squared-mass difference, since all components are at most one.

On the tail, H≤C/t and each denominator on tail coordinates is at least one. Integrating with D≤(1+2mt²)^(-1/2), using P≤1 for t≤1 and splitting at m^(-1/2), gives

    ||g_tail|| + ||g'_tail|| ≤ C√m log(4/m),
    |g_i| ≤ C√β_i log(4/m) for every discarded atom.

For the change of tail vectors on [0,T], the integrand difference is bounded by H exp(−mt²/3) √m (ηδ t⁴+2ηt²). Its integral is O(η/√m) by H≤C/t and δ≤m. Beyond T, putting x=t√η, and p=m/(2η)≥1/2, the integral of both tails is at most C√m∫₁^∞(3x)^(-p) dx/x ≤ Cη/√m. Multiplying the difference norm by the two norms gives an O(η log(4/m)) change in squared mass. The omitted fourth powers are at most CΣ_tail β_i² log⁴(4/m) ≤ Cη m log⁴(4/m)=O(η). Thus both terms of V have the asserted rate; the square of the total squared mass is 2-Lipschitz on [0,1].

If m>1/2 and η≤1/16, use H≤1 to bound the whole gradient difference by O(η) on [0,T] via the Gaussian exp(−mt²/3). On [T,∞) bound the Laplace products by (3t√η)^(-p) with p≥1/(4η)≥4, whose integral is O(η) uniformly. The same bounds make ∫ P bounded by an absolute constant, so omitted atomic fourth powers are O(Σ_tail β_i²)=O(η). The case η>1/16 follows by enlarging the constant since 0≤V≤3. If η=0 the objective is unchanged.

## Sharp two-coordinate example

Take β=(1−h,h) with h↓0 and retain only the first weight. With e=h/(1−h), let W=Y² (atomic tail) or W=1 (diffuse tail), where Y and Z are independent standard real normals. Both W have mean one. With c=√(2/π), write

    I(u)=E[(Z²+u)^(-1/2)],     F(u)=E[Z²/(Z²+u)^(1/2)].

Direct integration against the density c exp(−z²/2) on z≥0 gives

    I(u)=(c/2) log(1/u)+A+o(1),
    u I_derivative(u)→−c/2,
    F(u)=c + (c/4)u log u + Bu + o(u).

For the first identity subtract the constant density on [0,1], use dominated convergence on the difference, and integrate the constant density via arsinh(1/√u). For the second rescale z=√u v in the differentiated integral and use ∫₀^∞(1+v²)^(-3/2)dv=1. The third follows by integrating F_derivative=−(I+2u I_derivative)/2 and using F(0)=c.

The first coordinate is E F(eW) and the tail coordinate is √e E[W I(eW)], for both cases. The expansions may be averaged: after subtracting the displayed leading terms the I remainder is bounded by C(1+log⁺u), while the F remainder divided by u satisfies the same bound (use I≤u^(-1/2), F≤c for u≥1); W(1+|log W|) is integrable. Dominated convergence applies to the residuals multiplied by W. The head coordinate differences are O(e) because E W=1 cancels the e log e term. For the tail squares the difference, atomic minus diffuse, is

    − (c²/2) E[W log W] e log(1/e) + o(e log(1/e)).

The atomic tail fourth power is itself o(e log(1/e)), and the head converges to c. Consequently

    V∞(1−h,h) − V∞(1−h; dust h)
      = −c⁴ E[Y² log Y²] h log(1/h) + o(h log(1/h)).

The coefficient is strictly negative by strict convexity of x log x and E Y²=1. Dropping a single small atom can thus *raise* the objective by exactly the order used in the upper estimate; tail replacement is not automatically a lower bound.

## Scope and replay

Sources for the underlying matrix problem and Gaussian witnesses: [Kovalev §6](https://arxiv.org/html/2607.17373v1#S6) and [Davis §§1–2](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/). Davis already disproves the original rank-two guess. This follow-up studies error in the exact compact reduction, not another small-size witness. Run `node research/hardy-matrix-upper/spectral-tail-rate.mjs` for a floating-point boundary check of the signed limiting coefficient; the rate and sharpness use the written proof, not numerical quadrature. No Lean check, external review or priority claim. The O-rate proves convergence but gives no practical precision prescription until constants are made explicit. The substantive open target is still a certificate or a counterexample for the one-atom-plus-dust maximizer.
