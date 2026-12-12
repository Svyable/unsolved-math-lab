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

## Prime powers excluded at every height

At revision f981188 the unresolved variable was q. The next result is
`Seven.Gap.primePowerExcluded` in [FivePower.lean](FivePower.lean).
For every natural prime p and every natural k, including zero,

\[
  \mathrm{hit}(p^k)=\mathrm{false}.
\]

Primality is written as \(1<p\) and every natural divisor of p equals
1 or p. All proofs use Lean's Init library. The theorem `remaining`
reduces the exact ratio-five question to denominators admitting two
divisors incomparable under divisibility. The general case remains open.

### Why the denominator has to split

1. If q divides both \(X-i\) and \(Y-j\), for \(i=\pm2\) and
   \(-3\le j\le3\), expand F about i and j. The remainders after the
   linear terms are multiples of \(q^2\). Since \(F'(i)=-120\), the
   integer \(600(X-i)+F'(j)(Y-j)\) is divisible by \(q^2\).
   The four possible derivative values at j are −120, −36, 48 and 720.
   For \(X\ge1200\) and \(X<Y\le2X\) this integer is positive and at
   most \(3000X\). See `link`.
2. Every collision has \(q^2>3000X\) by `exceeds`. The argument below
   supplies a uniform bound with a checked finite base. Thus the entire
   denominator cannot divide two such entries simultaneously.
3. In fact \(q\mid\mathrm{lcm}(X-2,X+2)\). The gcd of these two entries
   divides 4. If X is odd this gcd is 1. If X is even the correction ratio
   forces Y even, so the gcd divides both s and t. Either way it divides g.
   Cancel it from \(gq=(X-2)(X+2)\) to obtain `dividesPair`.
4. If the divisors of q form a chain, divisibility by q of an LCM of
   positive integers forces one member divisible by q. Apply this first
   to the two entries, then to the equal LCM of the later block. This
   contradicts step 2. Prime powers have the chain property. The example
   \(12=\mathrm{lcm}(3,4)\) explains why the argument stops for split
   denominators.

### Closing the height range

[FiveSmall.lean](FiveSmall.lean) checks 1200 strict brackets
\(P(j)<5P(n)<P(j+1)\) for \(0\le n<1200\). Monotonicity excludes
**all** later starts for these n. The rest uses exact integers.

Suppose \(q^2\le3000X\). Squaring and using \(X^2=gq+4\) gives
\(q^3\le9200000g\). Since \(q\le p\le2q\) for the recovered numerator
p and \(g\mid900(25q^2-p^2)\), one has \(g\le22500q^2\) and hence
\(q\le210000000000\).

The lemma `cap` uses a rational c/d strictly above the seventh root of
25. If \(q\le Q\) and \(2(c^7-25d^7)Q\le d^6\), then
\(cq-dp\ge1\) and
\[
 (dq)^6\le(cq)^7-(dp)^7=(c^7-25d^7)q^7+d^7 A_7.
\]
The first term consumes at most half the left side. Using
\(g^2 A_7\le1100q^5\) gives \(g^2q\le2200d\). Consequently
\(q^7\le9200000^2\cdot2200d\). Two applications suffice.

| Q | c | d | resulting q bound |
|---:|---:|---:|---:|
| 210000000000 | 10488621994078 | 6622358970695 | 30000 |
| 30000 | 147924 | 93397 | 2000 |

Now \((gq)^2\le2200\cdot93397\cdot2000\), impossible since
\(gq=X^2-4\ge1400000\). No external search cutoff is assumed.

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
