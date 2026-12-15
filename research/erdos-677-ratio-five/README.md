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

## All seven positions and the shared multiplier

The results here extend [a4cb214](https://github.com/Svyable/unsolved-math-lab/commit/a4cb214c696ec9128fe62b19826c1d93d30044bf).
They concern disjoint length-seven intervals with equal LCM and
product ratio five. Write X=n+4, Y=m+4 and (Y²−4)/(X²−4)=p/q in
lowest terms. Set g=gcd(X²−4,Y²−4). As below, C(n)=p u and C(m)=5q u
for the products off positions 2 and 6.

### Fourteen prime witnesses

[Seven.Gap.All.fourteen](FiveAll.lean) constructs an injection from
Fin 7 × Bool to primes dividing the common LCM. Choose either block.
Each position supplies its own two distinct primes. The two choices
of block may reuse primes, so the lower bound is fourteen overall.

1. For any divisor d of the LCM whose divisors form a chain, there are
   positions X−i and Y−j both divisible by d. Taylor expansion of
   F(Y)=5F(X) makes d² divide 5F′(i)(X−i)−F′(j)(Y−j).
   The four slopes are −120, −36, 48 and 720. Checking their signs and
   sizes within the cone gives 0 < |5F′(i)(X−i)−F′(j)(Y−j)| ≤ 5000X.
2. Remove gcd(a,3600) from each entry a. If d divides two remainders,
   then d divides the distance 1 through 6 and therefore divides 60.
   It follows that d² divides both entries and hence both removed gcds.
   Now d³ divides their distance, forcing d=1.
3. Each remainder is too large to be a chain by step 1. Two incomparable
   divisors yield distinct primes after dividing out their gcd. Lean
   constructs the primes using strong induction with Init alone.

### Six prime factors in the multiplier

[Seven.Gap.All.six](FiveMass.lean) applies even to U=gcd(u,M(n)).
Every list of chain factors whose product is divisible by U has length
at least six. If six factors suffice, g ≤ 144000000000000. In particular
u needs at least six distinct primes by ordinary factorization. This
count and the fourteen witnesses can overlap.

Indeed D(n) divides 144, since 5D(n) divides 720. Thus u divides
144M(n) and u ≤ 144U. The bounds X⁵ ≤ 2C(n) and gp ≤ 4X² give

    g X³ ≤ 1152 U,       U² ≤ (5000 X)^s

for a cover by s chains. When s ≤ 5 this contradicts X > 10³⁰,
proved by the extended [integer strip](FiveStrip.lean). For s=6
cancel X⁶ to get the stated bound on g.

### All six residue pairs survive every fixed LCM modulus

[Seven.Gap.Lift.fixedModulus](FiveLift.lean) gives a limitation on this
approach. For every B>0, every lower bound N and each of the six start
pairs (n mod 25,m mod 25) in {20,21,22} × {19,23}, there are n≥N,
m≥n+7 with correction ratio five, 13X ≤ 10Y, 3Y ≤ 4X, and unequal
LCMs congruent modulo B. For a finite list of moduli take their product.
This leaves tests at growing precision or with sharper real constraints
open. The constructed examples do not satisfy the exact septic equation.

* For Y ≡ ±2 modulo 25 the increment F(Y+25z)−F(Y) has the form
  125z+625zb for an integer b. The lift adds 900·5^j times a digit to
  the later center. It preserves residues modulo 300 and corrects the
  next digit because 900/25 ≡ 1 modulo 5.
* Write B=5^k t with 5 not dividing t. Dilate both centers by a common
  positive multiple of 12t congruent to 1 modulo 125·5^k. This preserves
  the lifted septic congruence, makes the correction factors 36 and 180
  and makes both LCMs divisible by t. Cancellation gives the desired
  LCM congruence modulo B. The selected real slope rules out equality.
* Independent controls enumerate all five choices for each lifted digit
  and use a modular inverse for the dilation. The Lean proof uses a
  fifth-power induction.

**Remaining problem.** Couple the fourteen prime witnesses with the
same multiplier u and the sharp error 0 < 5X⁷−Y⁷ ≤ 70X⁵.
The fixed-modulus construction deliberately violates this sharper bound.
No contradiction for all ratio-five collisions follows yet.

## Eight distinct primes and four large coprime divisors

For centers X=n+4, Y=m+4 write (Y²−4)/(X²−4)=p/q in lowest terms.
For every ratio-five collision [bothSplit and threePowers](FiveEight.lean)
exclude a product of three prime powers on **either** side, even with
exponents zero. Lean proves the stronger chain version plus coprimality.
By ordinary prime factorization this forces at least four distinct primes
per side, eight in total. The count is a corollary of the formal statement.

For Q=q use rows a=X±2. For Q=p use a=Y±2. Define

    R(Q,a) = Q / gcd(Q,a²).

[completes](FiveResidual.lean) proves Q divides a²d exactly when R divides d.
[disjoint](FiveResidual.lean) proves the two R's for a given Q are coprime
since Q divides the LCM of its rows. Each R divides its Q, so the four
are pairwise coprime. The theorem `Seven.Gap.Mirror.bothPass` proves
**R² > 576000X for all four**. This applies to groups of factors distributed
across several columns. Earlier cell size arguments could exclude only
one column at a time.

### Reverse proof

* The [reverse polynomial](FiveMirrorPoly.lean) uses u=Y−2, t=X²−4.
  Reduce modulo X²=t+4, starting from 5Xt(t+3)(t−5)−F(u+2).
  The same 154 equations on 156 coefficients as below, with the
  multiplier 5 moved to the opposite term, give a new integer certificate.
  Lean checks divisibility by h¹³ when h divides Y−2 and X²−4.
* [cone](FiveMirror.lean) uses the seventh-power error bound to prove
  5X ≤ 4Y and 3Y ≤ 4X. In [the signed bounds](FiveMirrorBounds.lean)
  expand in A=4X−3Y, B=4Y−5X, so X=4A+3B and Y=5A+4B.
  This gives h¹³ ≤ 10¹⁵⁰ X⁶ for X>10⁸, also for Y+2 by reflection.
* If p divides (Y+i)²d for i=±2 and 0<d with d² ≤ 576000X,
  [the shared estimate](FiveRow.lean) gives X ≤ Y ≤ 10⁷h² for
  h=gcd(Y−i,g), g=gcd(X²−4,Y²−4). The same bound and descent as
  in the forward proof yield a contradiction. Two of three prime
  powers must share a row. The third has square at most 4000X by
  `reverseCap`, which uses all seven earlier positions.

### Removing the forced factor of five

Cancel one row before taking the gcd. For either center z, this gives
z−i dividing 4hd and 100z ≤ 404hd. Since 404²·576000 < 100²·10⁷,
the shared descent works up to d² ≤ 576000X. The individual cell
bound is at most 4000X, and 12²·4000 = 576000. Thus even multiplying
a single cell divisor by any integer through 12 cannot complete a
squared row. [padded](FiveEight.lean) proves neither p nor q equals
a·b·d·w with a,b,d chain divisors and 0 ≤ w ≤ 12.

[Five-column transfer](FiveCofactor.lean) proves 5 divides p using
the exact correction residues. Put r=p/5. Write C(n) for the product
of n+j over j=1,3,4,5,7. Cancelling the two distinguished factors in
the septic gives r C(m) = q C(n). Since gcd(q,r)=1, Lean obtains

    C(m) = q t,     C(n) = r t

with one common natural t. Both q and r still exclude three prime
powers. By ordinary factorization either 25 divides p or at least
nine distinct primes occur across p and q. This counting corollary
is not a separate Lean declaration.

In fact every C is divisible by five and 5 does not divide q. Thus
`sharedFive` proves t=5u and **C(n)=p u, C(m)=5q u** for one u.
The exceptional case has only six ordered residue pairs modulo 25.
If 25 divides p, `squareCase` forces n mod 25 in {20,21,22} and
m mod 25 in {19,23}, with 25 not dividing C(m). In center coordinates
X is 0 or ±1 and Y is ±2 modulo 25. These are necessary conditions only.

Both p and q are odd by `odd`. On odd centers compare X²−4 and Y²−4
modulo 2. For centers divisible by four use the same two factors
modulo 8. For centers congruent to two modulo four compare C(n)
and C(m) modulo 4 instead. The periodic correction ensures matching
classes, and coprimality rules out both reduced terms being even.

### Controls and remaining theorem

[Kernel tests](FiveMirrorTest.lean) reject the previous two-way grid
example (62830,80342) on both sides, with residuals 119 and 913.
Centers (104960,179828) have q=3·7·11·13 and p=5·41·43. The
forward grid passes but the reverse side has a one-cell completion.
Conversely, (600069,755187) passes both new residual tests with correction
ratio five and at least four distinct primes on each side, yet the LCMs differ.
These controls concern actual centers. No control claims a successful hit.

**Exact wall.** `Seven.Gap.Mirror.remaining` makes the ratio-five case
equivalent to `∀ q, Mirror.candidates q → hit q = false` in Seven.Gap.
The next case is two prime powers per row on both sides. Each pair must
exceed the new threshold while its factors obey the shared-position
bounds. An additional constraint is needed to exclude every such candidate.

## Earlier forward exclusion

Write X=n+4, Y=m+4, g=gcd(X²−4,Y²−4), q=(X²−4)/g and p=(Y²−4)/g.
For any ratio-five collision, [Three-factor exclusion](FiveTriple.lean)
rules out q=a b d when each factor divides one of the fourteen actual cells.
In particular `Seven.Gap.Row.threePowers` excludes **all** products of three
prime powers, allowing exponent zero. Together with `dual` this requires at
least four distinct primes below the fraction bar and three above, disjoint
by coprimality. This count uses ordinary prime factorization. Lean proves
the product exclusions directly.

1. [Row obstruction](FiveRow.lean). For i=±2 and any positive divisor d
   of a cell, suppose q divides (X+i)²d. Put h=gcd(X−i,g). Since gq=(X−i)(X+i),
   cancel X+i before reducing modulo X−i. Then X−i divides 4hd.
   The cell estimate d² ≤ 3000X now gives X ≤ 10⁷h².
2. [Polynomial](FiveRowPoly.lean). Put F(z)=z(z²−1)(z²−4)(z²−9).
   For i=2 work in u=X−2, t=Y²−4 with Y²=t+4. Multiply
   Yt(t+3)(t−5)−5F(u+2) by K₀(u,t)+Y K₁(u,t) of component degrees ≤11.
   The search imposed 154 homogeneous equations on 156 coefficients to
   cancel every u^a t^b Y^r with a+b<13 and a+2b+r>6, r=0,1.
   The kernel checks the resulting integer identity directly. Since h
   divides u and t, the remaining degree-six polynomial is divisible by h¹³.
   [Signed bounds](FiveRowBounds.lean) prove nonvanishing and give
   h¹³ ≤ 10¹⁵⁰ X⁶ for X>10⁸. Reflect both centers for the other sign.
3. Combining the inequalities gives h ≤ 10¹⁹² and X ≤ 10³⁹¹.
   Since h divides g, q ≤ 10¹⁴g³. [Descent](FiveDescent.lean) starts at
   q ≤ 10⁷⁸². Successive rational upper approximations c/b to the seventh
   root of 25 give g²q ≤ 2200b, hence q⁵ ≤ 10²⁸(2200b)³. The last
   step gives q ≤ 10²⁴ and (gq)² < 10⁵⁴, contradicting X>10¹⁴.
   [The strip](FiveStrip.lean) covers the complementary range.
4. Two of any three assigned factors share a row. Their product divides
   its square, contradicting step 1 combined with steps 2 and 3.
   More locally, `rowEscape` proves that for either row and every column
   j there is a different column k whose cell does not divide the product
   of cell j and the square of the opposite row's full entry.

**Converse control.** The denominator 18419912968496053762303845494
from lower mediants to the seventh root of 25 gives scale 2 and passes
the height, septic error, coprimality and scale divisibility tests in
`probe`. Yet 2q+4 lies strictly between consecutive squares. The kernel
computes a negative hit. This does not test every residual hypothesis.

**Distribution control.** For centers X=1300, Y=1708, `splitControl`
checks correction ratio five, g=12 and q=140833. The actual rows are
[11,1,1,1,1,1,59] and [31,1,1,7,1,1,1]. Their LCM is q. Every cell
passes the size bound and neither row squared times any cell covers q.
The forward divisibility holds but (Y²−4)/12=3·5·19·853 does not
divide the earlier LCM. This example refutes sufficiency of the forward
distribution and correction conditions. It fails the collision test.

**Two-way control.** [twoWayControl](FiveBoth.lean) goes further. Centers
62830 and 80342 have correction factors 24 and 120, g=1056,
q=2·7·17·113·139 and p=5·11·13·83·103. Each reduced factor divides
the other interval's LCM. In **both** orientations the fourteen cells
have the required LCM, obey the cell size bound and escape every cover
by one cell times a squared row. Yet the products fail the septic equation
and the LCMs differ. A contradiction needs additional information, for
example the accuracy forced by the septic, beyond these two grids.

**Earlier reduction.** `Seven.Gap.Row.tripleRemaining` reduces the ratio-five
case to proving `∀ q, Survives q → FourRequired q → hit q = false`.
The first remaining distribution to attack has two factors in each row.
The argument above permits this distribution. Other ratios remain separate.

## Splitting on both sides

Building on [13f4b3d](https://github.com/Svyable/unsolved-math-lab/commit/13f4b3d9300b31e769c41f750c3b24bd74864000),
let \(X=n+4, Y=m+4, s=X^2-4, t=Y^2-4\), and write
\(t/s=p/q\) in lowest terms with \(s=gq, t=gp\).

**Theorem.** If the collision exists, neither p nor q is a product of
two prime powers, even allowing exponent zero. They are coprime.
In particular at least three distinct primes occur on each side, hence
at least six overall by ordinary prime factorization. The precise Lean
result [dual](FiveDual.lean) excludes products of two numbers each of
whose divisors are totally ordered by divisibility, and proves coprimality.
[powerChain](FivePower.lean) supplies the prime-power specialization.
The six-prime count is a mathematical corollary, not a separate Lean declaration.

**Earlier reduction.** By `dualRemaining`, this ratio is excluded
if and only if `∀ q, Survives q → hit q = false`. This is still unproved.
A pairwise size bound alone cannot finish the proof. For example 101,
103 and 107 have LCM equal to their product and even the largest square is
smaller than that product. This is a control for the abstract inequality
only. It supplies no candidate collision.

### Fourteen actual cells

For \(i\in\{2,6\}\) and \(1\le j\le7\), form
\(d_{ij}=\gcd(q,n+i,m+j)\). In [FiveGrid](FiveGrid.lean),
`grid` proves that their LCM is q by its universal divisibility property.
For a proof without prime factorization, use the following twice. If
\(q\mid L=\mathrm{lcm}(a_i)\) and each \(\gcd(a_i,q)\mid w\),
then every \(a_i\mid w(L/q)\), so \(q\mid w\). First use the later block
for a fixed row, then the earlier pair. Every chain divisor of q fits
inside one cell by `chainCell`.

The tangent bound gives \(d_{ij}^2\le3000X\), whereas the new
\(q>3000X\) means even the **product** of any two cells is too small.
The reverse direction uses the later pair and the earlier seven positions.
Its derivative signs differ. Here \(10Y\le13X\) resolves the closest
case, and each chain divisor of p has square at most \(4000X<p\).

### Why the denominator beats two cells

1. [FiveReverse](FiveReverse.lean) certifies \(g^7\le10^{86}q^6\).
   To find the witness multiply \(W(t)-25W(s)\) by a polynomial of
   total degree at most ten, setting every coefficient of degrees seven
   through twelve to zero. The homogeneous linear system has 63 rows and
   66 columns. Clearing denominators and basis reduction yielded the
   multiplier in the file. The resulting low part L has degree at most
   six, while the high part at \((gq,gp)\) is divisible by \(g^{13}\).
   The proof checks the full identity and bounds \(0<L\le10^{86}s^6\)
   using nonnegative monomials in \(2s-t,t-s\) for \(s\ge10^6\).
   Thus \(g^{13}\le10^{86}(gq)^6\). No hypothesis about polynomial
   searches or the rank of the linear system enters the proof.
2. [FiveWidth](FiveWidth.lean) assumes \(q\le3000X\), so
   \(q\le10^7g\). The reverse estimate yields \(q\le10^{138}\)
   with slack. A sequence of certified applications of `cap` gives
   upper bounds \(10^{54},10^{26},10^{16},10^{13},10^{12}\) in turn.
   Each uses \(q^3\le10^{14}g^2q\le10^{14}\cdot2200d\).
   The last cap contradicts \(X>10^8\) since
   \((X^2-4)^2=g^2q^2\le2200\cdot808693981233289\cdot10^{12}\).
3. [FiveStrip](FiveStrip.lean) proves the needed lower bound on X.
   For \(1200\le X<Y\) the septic implies \(0<5X^7-Y^7\le70X^5\).
   On each window \([l,u]\), choose c/d above the seventh root of five.
   With \(j=cX-dY\), comparison of seventh powers gives
   \(0<j\le (c^7-5d^7)u/d^6 + 70d/l\).
   If \(rc=1+zd\) then \(X=(rj\bmod d)+dk\) for \(k=\lfloor X/d\rfloor\).
   The kernel checks these integer cells including window endpoints.
   Seventy-one overlapping windows use 19,263 cells to cover centers from
   1,200 through 1,667,718,169,966,656,900,000,000,000,000. The earlier strict product brackets cover
   smaller centers. The finite calculation is a component of the proof,
   not an extension of the much larger external search.

## Prime powers excluded at every height

At revision f981188 the unresolved variable was q. The next result is
`Seven.Gap.primePowerExcluded` in [FivePower.lean](FivePower.lean).
For every natural prime p and every natural k, including zero,

\[
  \mathrm{hit}(p^k)=\mathrm{false}.
\]

Primality is written as \(1<p\) and every natural divisor of p equals
1 or p. All proofs use Lean's Init library. The earlier theorem `remaining`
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
