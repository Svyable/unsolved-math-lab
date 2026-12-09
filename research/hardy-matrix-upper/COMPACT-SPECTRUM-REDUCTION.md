# From sharp Hardy matrix duality to a compact Gaussian extremal problem

**Target.** Let C_n be the best lower constant in [Kovalev's Hardy matrix duality, Conjecture 6.1](https://arxiv.org/html/2607.17373v1#S6), so C_n ||A||_(H⁴) ≤ ||A||_(H¹*) for all real n×n matrices. Let c_n be the proposed rank-two constant (6.5), already [disproved by Davis](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/); the [dimension-six replay](LOWER-COUNTEREXAMPLE-DIMENSION-SIX.md) is a sharpened witness, not the aim here. This note gives a two-way reduction for the **sharp normalized constant across all dimensions**, not another finite search.

## 1. Every dual extremum is a Gaussian gradient

For independent standard normals Z_i, set N(b)=E sqrt(Σ b_i² Z_i²) and g_i(b)=E[b_i Z_i²/sqrt(Σ b_j² Z_j²)]. At a nonzero b these are the derivatives of N: differentiability under the integral follows from the bound |N_Z(b+h)−N_Z(b)|≤||(h_i Z_i)_i|| and dominated convergence. The event of a zero denominator has probability zero. The same argument works directional-coordinatewise; in finite dimensions the dominated difference quotient gives the full derivative by the norm's differentiability off the zero event.

Normalize ||b||₂=1 and take b_i≥0. The finite-dimensional dual unit sphere in the positive orthant consists exactly of these g(b). Indeed any positive dual unit point has a supporting b by compactness of the primal unit ball. Coordinatewise absolute values may be taken because N is absolute and the point is nonnegative. The supporting point lies on the unit sphere, and differentiability makes its norming functional unique, equal to the gradient. Conversely each gradient is a norming functional. The gradient formula at a zero coordinate is zero. This converts the supporting-functional construction in Davis's proof from a way to get witnesses into an exhaustive parametrization.

The restriction to diagonal matrices loses nothing. Singular-value decomposition reduces a dual-norm input to a nonnegative diagonal one. When testing such a diagonal input against all matrices, averaging over diagonal sign conjugations deletes off-diagonal entries, preserves the trace pairing and does not increase H¹. This identifies the matrix dual in that basis with the vector dual of N up to the spherical factor m_n/n, where m_n=E||Z||₂. As in Davis's calculation, the fourth spherical moment has denominator n(n+2) and numerator V(g)=(Σg_i²)²+2Σg_i⁴. Thus the exact sharp constants satisfy

    (C_n/c_n)^4 = π²/(8 M_n),
    M_n = max_{Σ b_i²=1, b_i≥0} V(g(b)).

The M_n increase weakly under padding. Since N≤||·||₂, ||g||₂≤1, so M_n≤3.

## 2. The missing mass is a real part of the limit

Use the compact product-topology space of sequences β₁≥β₂≥⋯≥0 with Σβ_i≤1. For a profile define s=1−Σβ_i, the mass of weights that individually vanish, and let

    R² = s + Σ β_i Z_i²,
    g_i = √β_i E[Z_i²/R],    g_* = √s E[1/R],
    V∞(β) = (Σ g_i² + g_*²)² + 2Σ g_i⁴.

A coordinate of weight zero contributes exactly zero, including g_* when s=0, whether or not E[1/R] is finite. The series defining R² is finite a.s. because its expectation is one. It is positive a.s. The vector (g_i,g_*) has norm ≤1: for any finitely supported direction a including the dust coordinate, write its pairing as the expectation of the inner product of the random unit vector (√β_i Z_i,√s)/R with (a_i Z_i,a_*), then use Cauchy–Schwarz. This also bounds every finite truncation in the proof below. Note the asymmetry: diffuse weight contributes to the quadratic moment, not to the sum of fourth powers. Retaining only coordinate limits and dropping s would lose, for example, the profile β_i=0 for all i, for which V∞=1.

Let β^(m) retain the first m weights and transfer all further weight to s. If η is the largest transferred weight, then the following **dimension-free** estimate holds (including finite inputs):

    |V∞(β) − V∞(β^(m))| ≤ 78 η^(1/5).

In particular the error is at most 78/(m+1)^(1/5). The explicit rate is intentionally conservative; it is not a practical numerical bracket at high precision.

## 3. Uniform tail argument

The component formula by the elementary Laplace integral for 1/R is: integrate (2/√π) P(t)w(t), t≥0, where

    P(t)=exp(−s t²) Π_i (1+2β_i t²)^(-1/2),
    w_i(t)=√β_i/(1+2β_i t²),   w_*(t)=√s.

Tonelli proves the formula coordinatewise. The products and differentiated logarithms converge locally because Σβ_i≤1. In particular P(t)≤(1+2t²)^(-1/2)≤1/(√2 t) for t>0. Use exp(2s t²)≥1+2s t² and expand the other nonnegative factors; the linear term uses s+Σβ_i=1. Let S₁=s+Σ β_i/(1+2β_i t²). Then −P'(t)=2tP(t)S₁ and ||w(t)||²≤S₁. Cauchy–Schwarz on the tail gives the uniform vector bound

    ∫_T^∞ P(t)||w(t)|| dt
    ≤ [P(T) ∫_T^∞ P(t)/(2t) dt]^(1/2)
    ≤ 1/(2T).

It holds even as the dimension tends to infinity or as the profile approaches a pure spike. This avoids needing a uniform bound on the potentially divergent inverse moment E[1/R].

When comparing to β^(m), expand its dust coordinate back along the vector (√β_{m+1},√β_{m+2},…,√s) normalized by its length. The expansion is an isometry and the corresponding w vector has the original w components on the head and removes the denominators on the tail. Denote by ĝ the truncation gradient with this expansion. The vector integrand differences obey

    0 ≤ P−P_tr ≤ η t⁴ P,
    ||w−w_tr|| ≤ 2η t²,   ||w_tr||≤1.

For the first inequality use 0≤x−log(1+x)≤x²/2, the identity for the logarithm of P/P_tr, Σ_tail β²≤η, and 1−exp(−u)≤u. For the second, each adjusted tail component differs by at most 2ηt² times √β_i. On [0,T] use P≤1/(√2t), and on [T,∞) add the two tail bounds. For T≥1 the result, including 2/√π, is ||g−ĝ||≤3ηT⁴+2/T. Taking T=η^(-1/5) gives 5η^(1/5) for η>0; if η=0 the vectors coincide. Likewise each actual atomic g_i with β_i>0 is at most 3β_i^(1/4): integrate its own coordinate on [0,T] using P≤1, then use the vector tail bound with T=β_i^(-1/4). Both gradients have norm at most one. The squared-norm-squared term is 4-Lipschitz there and twice the sum of fourth powers of the retained coordinates is 8-Lipschitz there (bound the gradient norms, or restrict to the line segment). The omitted atomic fourth powers cost at most 2(max_tail g_i²)Σ_tail g_i²≤18√η. This gives 60η^(1/5)+18√η≤78η^(1/5).

## 4. Exact equivalence and remaining optimization

Finite-head V∞ is continuous in the first m coordinates: on any bounded t interval this follows by dominated convergence using the Laplace formula, with uniform integrated tails as above. The truncation bound makes V∞ a uniform limit of these continuous functions. The decreasing subprobability sequences form a closed subset of [0,1]^ℕ, hence compact. The function attains its maximum there.

Finite spectra with sum one are dense for this optimization: retain finitely many atoms and spread the remaining mass across k equal entries tending to zero. The same bound shows convergence to the given finite-head objective; then increase the head size. Consequently

    M∞ = lim_n M_n = max_profile V∞,
    inf_n (C_n/c_n) = (π²/(8M∞))^(1/4).

There is also a finite, compact certified bracket: let T_m maximize V∞ among profiles with at most m atoms plus diffuse mass. Then T_m≤M∞≤T_m+78/(m+1)^(1/5). Both directions are necessary: large finite spectra converge to allowed profiles, and every profile is approximable by finite spectra. No assumption about eigenvalue multiplicities, one spike, or the presence of dust in maximizers is made.

**Next question:** Is the maximizer one atom plus diffuse mass, or does splitting mass into two or more atoms improve the sharp constant? The existing rank-six counterexample and Davis's asymptotic ansatz do not answer it. A bounded exploratory two-atom scan did not beat the known one-atom-plus-dust basin; that is not a certified bound. Reproduce with `node research/hardy-matrix-upper/compact-spectrum-exploration.mjs`. Primary inputs: Kovalev §6 and Davis §§1–2 linked above. The compactification and inequalities above are a written proof with numerical sanity checks of special cases, not a Lean proof or a priority claim.
