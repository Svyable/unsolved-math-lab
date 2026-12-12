# How far apart could two seven-term LCM collisions be?

## Result

Write `M n 7` for the least common multiple of n+1 through n+7 and `P n 7`
for their product. A **ratio-five collision** has \(m\ge n+7\),
\(M(m)=M(n)\) and \(P(m)=5P(n)\). It may have any of the 180 compatible
ordered residue pairs modulo 60.

For ratio-five collisions \((n,m),(k,l)\) with \(n<k\), Lean proves

\[
 (n+4)^{13}\le 10^{65}(k+4)^{11}.
\]

This holds at every height. If \(n+4\ge10^{390}\), it gives
\((n+4)^7\le(k+4)^6\). Both statements allow arbitrary later starts m and l
subject to the respective collision hypotheses. See `Seven.Gap.product_gap`
and `Seven.Gap.lacunary`.

There is also an exact inverse. A single positive integer q determines
both starts of a putative collision by integer roots. The executable
`Seven.Gap.hit` recognizes exactly the reduced denominators that occur.
**Open** — prove `∀ q, hit q = false` or find a hit. Even that exclusion
would settle just one of the 22 length-seven ratios. No finite calculation
here supplies that missing quantifier.

## Pinned statements and attribution

- [FC 677](https://github.com/google-deepmind/formal-conjectures/blob/9bc65daced6ad17f08f3fada894af359ce75c38b/FormalConjectures/ErdosProblems/677.lean)
  has blob `303699d56147eb8edd96b0c493dd2b1e53af23e3`, unchanged from
  `89c8d112e9548c3509a3397cba0e047832052ebc`. Its main question ranges over
  all positive lengths. This package is a partial result in standalone Lean.
- [Lab #134](https://github.com/Svyable/unsolved-math-lab/blob/7a35bde117619c6be6614f041a3c4ba273bb5c3b/research/erdos-677-units/Seven.lean)
  supplies `Seven.M`, its divisibility characterization `universal`,
  and the correction \(D=P/M\) via `correction`, `mod60` and `exact_equation`.
  The convention includes n=0. No FC imports or FC proof claims are made.
- [Thomas Julsgaard, §10](https://aixiv.online/abs/2612.03214)
  and the [pinned source](https://github.com/T-Julsgaard/Erdos677/blob/a81ae3e2cba9c05200dad6be2e576f235a57fd03/src/paper/julsgaard-erdos677.tex)
  give the septic, the symmetric positions ±2, a stronger asymptotic
  shared-factor estimate, and an extensive finite search. The polynomial
  certificate, reconstruction and spacing proofs here were derived independently
  using those coordinates. They require none of the manuscript's search,
  curve computations or asymptotic estimates. No priority claim.

## The missing scale is recoverable

Put \(X=n+4, Y=m+4, s=X^2-4,t=Y^2-4\) and
\(g=\gcd(s,t),\ q=s/g,\ p=t/g\). With
\(F(x)=x(x^2-1)(x^2-4)(x^2-9)\), the product equation is
\(F(Y)=5F(X)\). Squaring it gives \(W(t)=25W(s)\) for

\[
 W(s)=s^7-42s^5-44s^4+465s^3+900s^2.
\]

Let \(A_i=25q^i-p^i\). Disjointness and the product equation give
\(s\ge100\) and \(s<t\le9s/5\). The quantitative part of
`FiveRounding.lean` gives two strict brackets

\[
 p^7<25q^7<(p+1)^7,\qquad
 (g-1)^2 A_7 <42 A_5 < g^2 A_7 .
\]

Thus \(p=\lfloor(25q^7)^{1/7}\rfloor\) and
\(g=1+\lfloor\sqrt{42A_5/A_7}\rfloor\). The final two square roots
recover X and Y. `FiveDecode.lean` proves this for a binary search on
integers and establishes injectivity of the denominator on collisions.
`FiveTest.lean` rechecks disjointness, correction ratio, product and
the reduced denominator. This stops spurious inputs, including q=140.
There p=221, g=1 and both radicands are squares, yet the starts 8 and
11 overlap.

Before testing both square roots, any possible hit must pass
`scale_divides` and `necessary`

\[
 g\mid900A_2,\qquad q\le10^{44}g^{11},\qquad
 0<g^2 A_7\le1100q^5.
\]

The next arithmetic question is whether these constraints and the two
square conditions force failure of the exact product or correction test
for every q. The congruence comes from dividing the squared equation by
\(g^2\) and reducing modulo g.

## A small auxiliary polynomial

For the height argument, seek L of total degree at most 11 with
odd total degrees only and Y-degree at most 6. Require

\[
 (Y^2-4)^6L=H(F(Y)-5F(X))+(X^2-4)^6J .
\]

Take the 33 monomials in that support, multiply each by
\((Y^2-4)^6\), reduce first by the monic septic in Y, then by
\((X^2-4)^6\) in X, and take a null vector of the coefficient matrix.
The rational nullspace has dimension three in the exploratory calculation.
Clearing denominators and reducing the lattice basis gave the 33 integer
coefficients recorded in `FiveAux.lean` (the Lean name is
`Seven.Gap.terms`). The rank and basis computation are unnecessary for
verification. Lean proves the displayed identity directly. The Python
control independently checks the zero remainder using only L.

The correction ratio forces \(X\equiv0,\pm1\) and \(Y\equiv\pm2\)
modulo 5. In all six cases \(L(X,Y)\ne0\bmod5\). This matters because
the identity alone would allow a zero witness. At an actual collision
\(s^6\mid g^6 L\), while \(2s\ge X^2\) and \(Y\le2X\).
The sum of the absolute coefficients weighted by \(2^j\) for monomials
\(X^iY^j\) is 16848039522154548333. It follows that
\(X\le10^{22}g^6\).

## Spacing

For a second pair write \(U=k+4,V=l+4,u=U^2-4,v=V^2-4\),
\(G=\gcd(u,v)\). The ray lemma rules out \(sv=tu\) when \(s<u\)
by comparing the two scaled polynomial identities. The nonzero
integer determinant is a multiple of \(gG\). Both points satisfy
\(0<25s^7-t^7\le1100s^5\) in their own coordinates. Comparison of
seventh powers bounds \(s|sv-tu|\le1100u\). Therefore
\(gG X^2\le2200U^2\). Raise to the sixth power and apply the two
height bounds to get the stated exponent 13/11.

## Replay

From the repository root with Lean 4.33.1 and Python 3.10+ available

```sh
bash research/erdos-677-ratio-five/replay-five.sh
```

The script checks the parent file hash, rejects proof escapes, builds
twice in empty directories with warnings fatal, compares logs, and checks
the named axiom reports against the three standard axioms. It runs the
independent integer controls both normally and under Python optimization.
The GitHub workflow checks out the pull request head SHA.
