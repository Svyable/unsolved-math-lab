# Two-frequency separation for signed covering laws

Status: written proof for the actual Fourier law; algebraic Lean modules are candidates until exact-head CI. This is a new research branch, not a claim of priority or a resolution of the original upper-existence problem.

Let X have any probability law on the reals and Y be the sum of h independent copies minus h-1 independent copies, r=2h-1≥3. For N≥2 let U be uniform on {1/N,...,1}. Write φ for characteristic functions and total variation δ for half the L1 distance (or its probability measure equivalent).

## Two harmonics

For any unit-modulus random variable Z, let m=E Z. The triangle inequality applied to E[(Z-m)^2] gives

    |E Z² - m²| ≤ E |Z-m|² = 1-|m|²,
    |E Z²| ≥ 2|m|²-1.

This holds without smoothness or a bounded support assumption. Apply it to Z=exp(iπX). Independence gives |φ_Y(t)|=|φ_X(t)|^r at both t=π and t=2π. For the uniform grid, the geometric series gives

    φ_U(2π)=0,
    |φ_U(π)|=1/(N sin(π/(2N))) ≥ 2/π > 7/11.

Since complex exponentials have modulus 1, the characteristic function error is at most 2δ. If δ≤1/35, then |φ_X(π)|^r > 7/11-2/35=223/385 > (5/6)^3, whereas |φ_X(2π)|^r≤2/35.

For r=3 the first bound forces a=|φ_X(π)|>5/6, so the second harmonic gives |φ_X(2π)|³ ≥ (2a²-1)³ > (7/18)^3 > 2/35, a contradiction.

For all r≥3 use p=r/3≥1 and convexity of x↦x^p on [0,1]. Since a^(r/3)>5/6, a²>1/2. Jensen at 1 and 2a²-1 yields a^(2p) ≤ (1+(2a²-1)^p)/2. Consequently (2a²-1)^r ≥ (2a^(2p)-1)^3 > (7/18)^3. The same contradiction follows. Thus δ>1/35 uniformly in h, even as h grows.

## Maximal Sidon consequence (written)

Retain the certified arithmetic-to-probability mass bridge and overlap identity. With the original conservative exception count, 35/34 bounds the reciprocal remaining overlap. For h=2,

    70 (N-2m²) < 34 max(2N,m³).

Hence liminf M(N)^3/N ≥ 35/17. The separate sharper exception count m²+choose(m,2) can replace 2m². For general B_h, once its collision and factorial-multiplicity bridges are proved, the same argument improves the counting coefficient h!(h-1)! by the *uniform* factor 35/34, rather than a factor deteriorating with h.

## Falsifiers and certification boundary

- A correlated triple X1=X2=X3=U gives the grid exactly; independence is essential.
- Independent but nonidentical X1=U, X2=X3=0 also gives the grid exactly; the common-source harmonic factor is essential.
- On the cyclic group Z/NZ, uniform input has uniform signed convolution. The half-frequency π is not a character on that quotient; this is an interval/integer-lift obstruction, not a cyclic coverage theorem.
- N=1 gives a point mass; the vanishing second grid harmonic requires N≥2.
- Finite harmonic Jensen and scalar thresholds are represented in HarmonicBridge.lean over a linearly ordered field. Actual complex characteristic functions, geometric grid coefficients, complex TV transfer, and the all-r power-mean inequality still require their own Lean assembly. No proof status is inherited from the quartic theorem.
- Prior art checked: the elementary maximal-Sidon bound and construction discussion (https://erdosproblems.ai/wiki/research/small_maximal_sidon_attack); the distinct ordinary largest-Sidon constant (https://teorth.github.io/optimizationproblems/constants/5a.html). This is not an exhaustive novelty check.
