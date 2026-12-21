# Velocity-floor maximum for a scalar locality envelope

Svyable research, directed by Sven Hardy Benson. See [Isaac H. Kim, Proposition 2 and §5](https://hexagonmath.org/pdf/2612.03328v1) and [Dave Goel, Lemma A.12](https://hexagonmath.org/pdf/2612.04109v1).

For t ≥ 0 write E(v,s,t) = min(t, v t² exp(v(t−s))). If V > 0, v ≥ V and Vs ≥ e+1, then E(v,s,t) ≤ E(V,s,t). The lower integral against any nonnegative weight attains its maximum at V. Here s is held fixed, not the unscaled separation R = vs.

When V(s−t) ≥ 1, use v/V ≤ exp((v−V)(s−t)) to compare the quadratic terms. Otherwise the floor already attains the linear cap. Lean verifies this comparison and the integral maximum. A separate file checks the pointwise uniform e^(−s) majorant and interval saturation at unit velocity.

Not yet formalized: asymptotics for the specific weight π/sinh²(πt) or any Hamiltonian saturation. No novelty or submission claim.
