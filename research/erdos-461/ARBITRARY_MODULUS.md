# FV-461-02 — Concentration in arbitrary progressions with a prime influence budget

**Status:** written, independently audited in-session; full Lean pending; priority open.

The audit is a separate in-session mathematical review, not human peer review. The finite mechanism below is a proposed Lean landing target. A successful build of a finite lemma does not certify this entire analytic theorem. All Lean statuses remain pending the current exact-head CI until an exit-zero build and axiom audit have actually been observed.

## Priority correction

The normal-order statement in `FV-461-01.md` is not a defensible new-theorem claim. Yi Yu's indexed author abstract, dated December 1, 2026, already claims a stretched-exponential exceptional density for the same count, centered at the same constant, and additionally claims uniformity in smooth-modulus progressions:

- [aiXiv:2612.00184](https://aixiv.online/abs/2612.00184), source DOI [10.5281/zenodo.24705985](https://doi.org/10.5281/zenodo.24705985).
- [aiXiv:2612.00879](https://aixiv.online/abs/2612.00879) claims a second-order typical formula in smooth-modulus progressions.
- [aiXiv:2612.00957](https://aixiv.online/abs/2612.00957) claims a finite-progression transfer.

These are statement-level overlap findings. Their pages label the proofs written, AI-reviewed, and not Lean-formalized. The linked Zenodo PDFs were not retrievable in this audit, so their proofs and licenses have not been independently checked. The aiXiv API gives the license as “See original source.” No external proof text or source code is imported here.

The candidate extension in this note permits **every positive modulus**, charging explicitly for its prime divisors between the concentration cutoff and the window length. A focused search found no explicit statement of this extension; the inaccessible full texts leave its priority unresolved. The concentration method and deleted-coordinate argument combine established tools. Do not advertise them as a new discovery before that comparison is complete.

## 1. Exact target

For integers `t >= 2` and `m >= 1`, use the strict prime cutoff and retain multiplicities:

\[
s_t(m)=\prod_{p<t}p^{v_p(m)},\qquad
f(n,t)=\left|\{s_t(n+i):1\le i\le t\}\right|\quad(n\ge0).
\]

Write

\[
V_t=\prod_{p<t}(1-1/p),\qquad
c_t=1-V_t\sum_{u=1}^{t-1}\frac1u,\qquad
c_*=1-e^{-\gamma}.
\]

Every prime-indexed product or sum in this note is over primes. For a real `y >= 2` and an integer `q >= 1`, define

\[
R(t,y,q)=\{p:y\le p<t,\ p\mid q\},\qquad
D(t,y,q)=\frac1t\sum_{p\in R(t,y,q)}
\left\lceil\frac tp\right\rceil.
\]

For a property `E(n)`, its relative natural density in the progression is

\[
d_{a,q}(E)=\lim_{N\to\infty}\frac1N
  \left|\{0\le k<N:E(a+qk)\}\right|.
\]

**Written theorem.** For every `epsilon > 0` there exist `0 < alpha < 1`, `c > 0`, and an integer `T >= 2`, depending only on `epsilon`, such that for every integer `t >= T`, every integer `q >= 1`, and every integer `a >= 0`, the density below exists and

\[
d_{a,q}\!\left(
\left|\frac{f(n,t)}t-c_*\right|
  >\varepsilon+D(t,t^\alpha,q)
\right)
\le 2\exp(-c t^\alpha).
\tag{1}
\]

The progression parameters are quantified after `T`; they may depend arbitrarily on `t`. The density limit is taken with `t`, `q`, and `a` fixed.

This is informative when the intermediate prime factors of `q` have small total reciprocal mass. In particular,

\[
D(t,y,q)\le 2\sum_{p\in R(t,y,q)}\frac1p
\le\frac{2|R(t,y,q)|}{y}.
\tag{2}
\]

Prime divisors of `q` at least `t` have no effect on this budget. A modulus supported on primes below `y` has zero budget. No uniform pointwise lower bound for all `n` follows from (1).

## 2. Shape of the finite mechanism: delete, then count promotions

Fix the factors at every prime except one prime `p`. Remove that prime's factor and let `H` be the number of positions at which the remaining product already crosses a given threshold. Restoring a positive prime-power factor can only promote a position from below the threshold to above it.

If `G` and `G'` are the counts before and after changing the `p` coordinate, then

\[
G=H+E,\qquad G'=H+E',\qquad
0\le E,E'\le\left\lceil\frac tp\right\rceil.
\]

Consequently,

\[
|G-G'|\le\left\lceil\frac tp\right\rceil.
\tag{3}
\]

Each promotion budget has that size because the removed prime can change a position only when it divides that entry, and a length-`t` interval contains at most `ceil(t/p)` multiples of `p`. Adding the sizes of both affected supports gives an unnecessary factor of two. Equation (3) uses their common baseline.

For a set of changed primes, sequential replacement gives the sum of the budgets in (3). A stronger direct version removes the whole set at once: if `K_R` counts positions divisible by at least one removed prime, then

\[
H\le G\le H+K_R.
\tag{4}
\]

These are finite deterministic statements. They require no distributional or asymptotic hypothesis.

## 3. Finite integer-parameter bridge

Assume:

- `t` and `A` are integers with `A >= 2` and `A^2 <= t`;
- `2 <= y < t` is real;
- for every prime `p < t`, `E_p` is the least integer with `p^(E_p) >= A*t`.

The larger cap `A*t`, rather than `t`, keeps the lower-mean calculation entirely in a finite probability space. Put

\[
Q=\prod_{p<t}p^{E_p},\quad
Q_< =\prod_{p<y}p^{E_p},\quad
Q_\ge=\prod_{y\le p<t}p^{E_p}.
\]

For any nonnegative integer `m`, including a residue representative, define the capped factors by gcd:

\[
U(m)=\gcd(m,Q_<),\quad W(m)=\gcd(m,Q_\ge),\quad
C(m)=\gcd(m,Q)=U(m)W(m).
\tag{5}
\]

The last equality follows from coprimality of the two moduli. These gcds are positive, divide their arguments, and depend only on the appropriate residue coordinates. This definition avoids an infinite geometric-valuation space.

For `m >= 1`, capping at these prime powers preserves every smooth component below `A*t` and every predicate `s_t(m) >= z` with `0 < z <= A*t`. In particular,

\[
s_t(m)<t\Longleftrightarrow C(m)<t,
\qquad s_t(m)=C(m)\text{ whenever either is below }t.
\tag{6}
\]

To check this, if a prime valuation is truncated then its capped prime power alone is at least `A*t`. If no valuation is truncated then the products agree.

Two equal positive divisors at least `t` cannot divide two distinct entries of a length-`t` window: they would divide a positive difference smaller than `t`. Thus both the original and capped components are injective on the positions where their values are at least `t`. Together with (6), this proves the exact finite representation

\[
f(n,t)=\left|\{C(n+i):1\le i\le t\}\right|.
\tag{7}
\]

Hence `f` is periodic with period `Q`. This independently capped gcd representation must not be replaced by `min(s_t(m),t)`, which collapses distinct large values to a single value.

Define counts

\[
G_-(n)=\#\{1\le i\le t:W(n+i)\ge t\},
\]

\[
G_+(n)=\#\{1\le i\le t:A^2W(n+i)\ge t\},\qquad
B(n)=\#\{1\le i\le t:U(n+i)>A\}.
\]

Set `K_0 = floor((t-1)/A)`. The deterministic envelope is

\[
G_-(n)\le f(n,t)\le K_0+G_+(n)+B(n).
\tag{8}
\]

For the lower bound, positions counted by `G_-` have distinct capped divisors at least `t`. For the upper bound, there are at most `K_0` distinct positive capped values satisfying `A*C < t`. If `A*C >= t` and `U <= A`, then `A^2*W >= t`. Count all remaining positions separately.

Introduce the explicit finite quantities

\[
L_y=\sum_{p<y}\frac{\log p}{p-1},\qquad
R_E=\frac1t\sum_{p<y}E_p\log p,
\]

\[
b_- =V_t\sum_{u=t}^{At-1}\frac1u+\frac{L_y}{\log A},
\tag{9}
\]

\[
b_+ =\frac{K_0}{t}
 +V_t\sum_{u=\lceil t/A^2\rceil}^{t-1}\frac1u
 +\frac{L_y+R_E}{\log A}.
\tag{10}
\]

**Finite written theorem.** For every `r > 0`, `q >= 1`, and `a >= 0`, the relative density of the union of the two events

\[
\frac{f(n,t)}t<c_t-b_- -D(t,y,q)-r,
\qquad
\frac{f(n,t)}t>c_t+b_+ +D(t,y,q)+r
\tag{11}
\]

is at most

\[
2\exp(-r^2y/4).
\tag{12}
\]

Everything up to this point has finite data. The only probability theorem needed for (12) is the ordinary one-sided bounded-differences inequality on a finite product space.

### 3.1. Uniform-residue atoms and the two means

Take `n` uniformly modulo `Q`. Its prime-power coordinates are independent by CRT. For every positive `t`-smooth integer `u < A*t`, each valuation of `u` is strictly below the corresponding cap. Therefore

\[
\Pr(C(n)=u)=\frac{V_t}{u}.
\tag{13}
\]

For a nonsmooth `u`, the probability is zero. In particular all `1 <= u < t` are smooth, so

\[
\Pr(C(n)\ge t)=c_t.
\]

The finite valuation layers give

\[
\mathbb E\log U(n)
=\sum_{p<y}\log p\sum_{j=1}^{E_p}p^{-j}\le L_y.
\tag{14}
\]

If `C >= A*t` and `U <= A`, then `W >= t`. The atom formula, after discarding the smoothness restriction in the intermediate band, and Markov's inequality give

\[
\Pr(W\ge t)\ge
c_t-V_t\sum_{u=t}^{At-1}\frac1u-\frac{L_y}{\log A}
=c_t-b_-.
\tag{15}
\]

Since `U >= 1`, the event `A^2*W >= t` implies `A^2*C >= t`. All integers below `t` are smooth, so

\[
\Pr(A^2W\ge t)\le
c_t+V_t\sum_{u=\lceil t/A^2\rceil}^{t-1}\frac1u.
\tag{16}
\]

Translation by each offset preserves the uniform residue law. Thus (15) and (16) are also the corresponding bounds on `E(G_-/t)` and `E(G_+/t)`.

### 3.2. Deterministic small-prime cost

For every fixed `n`, the interval contains at most `t/p^j + 1` multiples of `p^j`. Summing the logarithmic valuation layers yields

\[
\frac1t\sum_{i=1}^t\log U(n+i)\le L_y+R_E.
\]

Every position counted in `B` contributes more than `log A`, so

\[
\frac{B(n)}t\le\frac{L_y+R_E}{\log A}.
\tag{17}
\]

This bound holds for every residue, including a residue selected adversarially by the progression.

### 3.3. Bounded differences

Each `G` depends only on the coordinates at primes `p >= y`. Changing one such coordinate leaves the product with that prime deleted unchanged at every position. Equations (3) and (5) give the coordinate oscillation bound

\[
c_p=\frac{\lceil t/p\rceil}{t}\le\frac2p
\]

for either normalized count. Hence, for `y >= 2`,

\[
\sum_{y\le p<t}c_p^2
\le4\sum_{k\ge\lceil y\rceil}\frac1{k^2}\le\frac8y.
\tag{18}
\]

The one-sided bounded-differences inequality bounds each required tail by `exp(-r^2*y/4)`. One lower tail for `G_-` and one upper tail for `G_+` suffice. If there are no large-prime coordinates, both counts are constant and their stochastic tails are zero.

### 3.4. Exact progression conditioning, including partial prime powers

For every `p < t`, put

\[
r_p=\min(E_p,v_p(q)),\quad m_p=p^{r_p},\quad
\rho_p=a\bmod m_p.
\]

The uniform progression residue law is product-uniform on the sets

\[
\mathcal C_p=
\{x\in\{0,\ldots,p^{E_p}-1\}:x\equiv a\pmod{m_p}\}.
\tag{19}
\]

Indeed the progression modulo `Q` has period `Q/gcd(Q,q)` and visits each residue congruent to `a` modulo `gcd(Q,q)` exactly once. Division by the gcd reduces this assertion to multiplication by a unit modulo `Q/gcd(Q,q)`. CRT then identifies the accessible residues with the product in (19).

There is an explicit coupling. Start with independent uniform full coordinates `X_p` and replace them by

\[
Y_p=m_p\left\lfloor\frac{X_p}{m_p}\right\rfloor+\rho_p.
\tag{20}
\]

Every allowed target coordinate has exactly `m_p` preimages, so `Y` has precisely the law in (19). If `p` does not divide `q`, then `m_p=1` and `Y_p=X_p`. Partial powers are retained: when `0 < r_p < E_p`, the higher digits still vary uniformly.

Changes at primes below `y` do not affect either `G`. Replacing the remaining changed coordinates one at a time and using (3) gives, pointwise under this coupling,

\[
\left|G_\pm(Y)/t-G_\pm(X)/t\right|\le D(t,y,q).
\tag{21}
\]

Combine (8), (17), and (21). A violation of either inequality excluded in (11), evaluated at `Y`, forces the corresponding full-uniform tail for `G_-(X)` or `G_+(X)`. The two bounds from Section 3.3 give (12). Periodicity converts the exact finite probability into the relative natural density. This argument does not assume that conditioning leaves the coordinates fully uniform.

## 4. Closing the asymptotic statement

Choose `0 < delta < 1/4` and then `0 < alpha < 1` sufficiently small. Take

\[
A=\lfloor t^\delta\rfloor,\qquad y=t^\alpha.
\]

For sufficiently large `t`, all finite-bridge assumptions hold. Chebyshev's prime bound and partial summation give `L_y <= C log y` for an absolute constant. Minimality of each cap gives

\[
E_p\log p\le\log(At)+\log p
\le(2+\delta)\log t,
\]

and therefore

\[
\frac{R_E}{\log A}
=O\!\left(\frac{y}{t\delta}\right)=o(1),
\qquad
\frac{L_y}{\log A}=O(\alpha/\delta).
\]

Mertens' product theorem gives `V_t log t -> exp(-gamma)`, and harmonic sums give

\[
c_t\longrightarrow c_*,\qquad
b_-=O(\delta+\alpha/\delta)+o(1),\qquad
b_+=O(\delta+\alpha/\delta)+o(1).
\]

For a fixed `epsilon`, choose `delta` small enough and then `alpha` small enough that the two limiting deterministic errors are small compared with `epsilon`. Take a fixed `r > 0` proportional to `epsilon`, and increase `T` until

\[
|c_t-c_*|+\max(b_-,b_+)+r\le\varepsilon
\]

for every `t >= T`. Equations (11) and (12) then imply (1), with `c=r^2/4`. None of these choices depends on `a` or `q`.

The classical input is unconditional. For bounded differences, see Colin McDiarmid, [On the method of bounded differences](https://doi.org/10.1017/CBO9781107359949.008), *Surveys in Combinatorics 1989*, pp. 148–188. The analytic prime estimates are Chebyshev's bound and Mertens' product theorem; their Lean interfaces remain formalization work.

## 5. Derived asymmetric refinement

This refinement is justified by the same finite argument but is not the first Lean landing target.

For `R = R(t,y,q)`, define

\[
K_R(a,t)=
\#\{1\le i\le t:\exists p\in R,\ p\mid a+i\},\qquad
\rho_R=1-\prod_{p\in R}(1-1/p).
\]

Delete all primes in `R` from a large-prime threshold product, obtaining the count `H`. In the coupling (20), the remaining large-prime coordinates agree, so `H(X)=H(Y)`. Equation (4) gives

\[
G(X)\le H(X)+K_R(X),\qquad
G(Y)\le H(Y)+K_R(a,t),\qquad G(X),G(Y)\ge H(X).
\]

Here `K_R(Y)=K_R(a,t)` because every `p` in `R` divides `q`. For each fixed position in the full-uniform law, CRT gives probability `rho_R` of divisibility by at least one prime in `R`; consequently `E K_R(X)=t*rho_R`. Taking means yields

\[
\mathbb E(G(Y)/t)\ge\mathbb E(G(X)/t)-\rho_R,
\quad
\mathbb E(G(Y)/t)\le
\mathbb E(G(X)/t)+K_R(a,t)/t.
\]

The coordinates of `Y` are independent on their restricted sets. Their oscillations are no larger than the full-coordinate bounds in (18). Apply bounded differences directly on this product of restricted sets. The finite theorem (11)–(12) therefore remains valid with the lower occurrence of `D` replaced by `rho_R` and the upper occurrence replaced by `K_R(a,t)/t`. Both replacements are at most `D`.

This identifies two distinct costs: the ordinary density of the removed residue cover for the lower tail, and its actual coverage of the specified window for the upper tail. It does not remove either cost from the uniform pointwise problem.

## 6. Falsifiers and boundary tests

1. **Deleting the modulus budget is false.** Let `Q_t` use caps at least `t`, let `q=Q_t`, and let `a=0`. Periodicity gives `f(kq,t)=f(0,t)` for every `k`. If `t` is composite then every integer from `1` to `t` has all prime factors below `t`, so `f(0,t)=t`. If `t` is prime and `t >= 3`, the last component is `1`, so `f(0,t)=t-1`. For any fixed `epsilon < exp(-gamma)`, the budget-free exceptional density is therefore `1` for all sufficiently large `t`, contradicting a stretched-exponential upper bound.

2. **Freezing a partial prime power is false.** With `t=4` and the original caps at least `t`, `Q_t=36`. In the progression `n=2k`, the coordinate modulo `4` takes both values `0` and `2`. Conditioning on divisibility by `2` does not freeze the coordinate to `0` modulo `4`. Formula (20) has two preimages for each of the two allowed values.

3. **Capping the entire component by one value is false.** Distinct values `4` and `8` become the same value under `u -> min(u,4)`. Independent prime-power caps retain a divisor of each entry, and the short-window gap controls repeated large divisors; an arbitrary clipping map does not.

4. **The gap condition is necessary.** A common divisor `4` divides both `4` and `8`; distinctness fails once the permitted gap reaches that divisor.

5. **Positive conditioning checks.** Test `q=1`; a modulus coprime to `Q`; a prime divisor at least `t`; partial powers `0 < v_p(q) < E_p`; saturated powers `v_p(q) >= E_p`; a modulus supported below `y`; and `q=Q`. The arithmetic retraction must agree with direct progression enumeration, including its fiber counts.

6. **The arithmetic sensitivity constant is attained.** Set `t=4`, `A=2`, `y=2`, and `Q=72=2^3*3^2`, so the caps are the least prime powers at least `A*t=8`. The residues `n=35` and `n'=26` agree modulo `9` and differ only in the `2` coordinate. Their capped gcd windows are `[36,1,2,3]` and `[9,4,1,6]`. Threshold counts at `4` are respectively `1` and `3`. Their difference is exactly `2=ceil(4/2)`, proving that the constant one in (3) is attained for an actual capped-prime CRT instance. This is a sharpness witness for the threshold count, not a claim that the distinct-component count itself changes by two in this example.

## 7. Formalization boundary and next declarations

The written proof has no unproved number-theoretic hypothesis. Its **Lean proof is incomplete**. A clone of a finite lemma inherits its proof plan, not certification of the theorem above. Until the exact-head build and axiom checks are observed, all new Lean declarations remain candidates.

| Component | Exact target-side obligation |
| --- | --- |
| Capped arithmetic | `gcd(m,Q)` agrees with the strict-cutoff smooth component below the cap and preserves the relevant thresholds. |
| Occupancy | Equal divisors at least the window length force equal positions; derive (7) and (8). |
| Promotion budget | Deleting one positive factor gives a common threshold baseline; prove (3), then sum coordinate budgets. |
| Residue arithmetic | Prove interval multiple count `<= ceil(t/p)` and invariance of other gcd factors when one CRT coordinate changes. |
| Conditioning | Prove the exact fiber sizes and pushforward law of (20), with partial powers retained. |
| Finite probability | Establish capped atoms, finite logarithmic layer sums, and the two one-sided bounded-differences tails. |
| Analytic closure | Supply Chebyshev/Mertens/harmonic estimates with the stated quantifier order. |
| Density transfer | Identify finite uniform progression probabilities with relative natural densities. |

For core arithmetic, start with gcds instead of introducing p-adic valuations everywhere: gcd periodicity and divisibility are elementary, while pairwise coprimality splits the prime blocks. Prove the bridge to the original prime-factor-list definition once. No analytic conclusion should be inserted as a hypothesis into a declaration advertised as closing that conclusion.
