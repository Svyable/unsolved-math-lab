# Erdős #677 — prior art / exact statement (attack piece A)

Checked live 2026-12-11 (CST). Labels: **PURE** = statement/source verified live;
**CLAIM** = public claim, not independently peer-reviewed here; **written/computational**
as marked. No PR. Win condition for the attack: a certified disjoint collision
$M_k(n)=M_k(m)$, $m-n\ge k$, or a proof none exists — for the full FC statement below.
Lengths $\le 6$ and the published length-7 cutoff are **not** original targets.

## 1. Exact statement

$M(n,k)=\operatorname{lcm}(n+1,\dots,n+k)$. Is $M(n,k)\ne M(m,k)$ for all
$m\ge n+k$? — T. F. Bloom, Erdős Problem #677, https://www.erdosproblems.com/677
(page last edited 30 Sep 2025; sources [Er79][Er79d][ErGr80], Guy B35).

Formal Conjectures (live docs, `category research open`, proof `sorry`):

```lean
theorem erdos_677 :
    ∀ (m n k : ℕ), k > 0 → m ≥ n + k → lcmInterval m k ≠ lcmInterval n k
```
https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/«677»/
(repo: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/677.lean)
where `lcmInterval n k = (Finset.Ioc n (n+k)).lcm id`, i.e. lcm of $\{n+1,\dots,n+k\}$.

Edge cases, pinned:
- **$n=0$ allowed** ($m,n,k\in\mathbb N$, only $k>0$). Block is $\{1,\dots,k\}$.
  Danesh–Bianchetti likewise take $k\ge1$, $n\ge0$.
- **$d=m-n=k$ allowed** ($m\ge n+k$, adjacent disjoint blocks included). This is the
  FC/Bloom form. Note: Erdős's original 1979 wording is reported with strict
  $m>n+k$ in some renderings; the adjacent case is nevertheless already excluded
  for all $k$ (below), so the distinction is now moot for a counterexample search,
  but a Lean proof must still cover $d=k$ to match FC byte-for-byte.
- $k=1,2$ trivial: $M(n,1)=n+1$, $M(n,2)=(n+1)(n+2)$, strictly increasing.
- Overlapping collisions exist and do **not** disprove #677, e.g.
  $M(2,3)=M(3,3)=60$, $M(1,4)=M(2,4)=60$, $k=6$: $(3,4),(5,6),(13,15)$.
- Different-length equalities in FC docstring: $M(4,3)=M(13,2)=210$,
  $M(3,4)=M(19,2)=420$ (`lcmInterval_eq_example1`, by `decide`). Erdős expected
  very few $M(n,k)=M(m,\ell)$, $m\ge n+k$, $\ell>1$, and none for $\ell\ge k$;
  stronger 1979 conjecture: disjoint $k>2$ block products cannot (beyond finitely
  many exceptions) have the same prime-factor set. Neither is the FC target.
- Fixed $k$: Thue–Siegel ⇒ only finitely many disjoint collisions (Bloom page,
  after Erdős–Graham 1980, p.76, stated there without proof/reference).
  Finiteness per $k$ is not uniform nonexistence in $k$.

Historical: P. Erdős, "Some unconventional problems in number theory",
*Math. Mag.* 52 (1979), 67–70, item 2; same title, *Acta Math. Acad. Sci. Hungar.*
33 (1979), 71–80, §3 p.78; Erdős–Graham (1980). Guy, *Unsolved Problems in
Number Theory* (2004), B35.

## 2. Coverage table (what is already done)

| Regime | Status | Source / label |
|---|---|---|
| $k=1,2$ | closed, trivial monotonicity | elementary |
| $k=3$ | no disjoint collision; only (any-gap) collision $(2,3)$ | Danesh–Bianchetti Thm 20 (Thue equations, PARI/GP certified) |
| $k=4$ | no disjoint collision; product eq. solutions $(n,m)=(1,2),(4,6)$, gaps $<4$ | Danesh–Bianchetti Thm 21 via Ponnudurai (1975) |
| $k=5$ | **CLAIM closed**: 7 genus-2 curves, ratios $2,3/2,4,6,12$ (Vogler elliptic-log bounds), $4/3$ (elliptic Chabauty), one mod-4 local obstruction | Julsgaard preprint 30 Nov 2026 + aiXiv packet 9 Dec 2026 (below); independent review: PARTIAL, much closer, genus-2 log/height constants replayed not recomputed another way |
| $k=6$ | **CLAIM closed, independently reviewed VERIFIED**: 4 elliptic curves, defect ratios $\{2,5/2,5,10\}$, elliptic logarithms (David) + lattice reduction; overlapping collisions exactly $(3,4),(5,6),(13,15)$ | MaxwellLaw repo 25 Oct 2026; Julsgaard 30 Nov/2 Dec 2026; Kawane re-derivation, Zenodo 10.5281/zenodo.24816687, reviewed VERIFIED 4 Dec 2026 |
| $k\le6$ combined | "answers Erdős's question for every $k\le6$; paper also explains why these methods stop at length seven" | aiXiv:2612.03214 packet, published 2026-12-09, https://aixiv.online/abs/2612.03214 — AI-authored (Codex/Claude), verifiers in repo, elementary reductions Lean-checked, **not yet independent human peer review**. Caution: the ID collides with an unrelated arXiv:2612.03214; cite as aiXiv, never arXiv. |
| Adjacent $d=k$, all $k\ge1$ | no collision | Danesh–Bianchetti Thm 19 (Sylvester–Schur + Nagura; $m>5k$ Prop. 18). Independent elementary reproof: https://www.erdosproblemaday.com/day/677-lcm-bridge (6 Dec 2026 update; priority explicitly Danesh–Bianchetti) |
| Any counterexample | $m>5k$, $n\ge k$, $d<2(n+k)$, $m<5n$, $d>\sqrt{k}(m+1)/6$; $d\ge c_\eta k^{3/2-\eta}$, $n,m\gg k^{40/21}$ for large $k$ | Danesh–Bianchetti Main Thm, Prop. 18/22, Thm 23 |
| Three-site reduction | sufficiently large collision ⇒ ≥3 active progression/transport sites + a moved (off-diagonal) transport packet; 0/1/2-site regimes eliminated for $k=5,6$ by exact certificates | Danesh–Bianchetti (below) — a reduction, **not a resolution** (authors' own label) |
| Computation | no disjoint collision in large sweeps, e.g. $k=3$–$42$, pairs $<5\cdot10^7$/$10^8$ (repeats earlier laaielichter/erdos-677, Oct 2026, $k\le100$ to $10^8$); $k=5$–$18$, $n,m\le10^7$: 336 equalities, all overlapping | erdosproblemaday reviews, 1–4 Dec 2026: https://www.erdosproblemaday.com/submission/a3zty3 , https://www.erdosproblemaday.com/submission/t9m455 — computational evidence only |
| Different lengths vs $\ell=2$ | complete lists: $M(n,3)=M(m,2)$: $(4,13),(153,1363)$; $M(n,4)=M(m,2)$: $(3,19),(8,43)$; $M(n,6)=M(m,2)$: $(1,19)$ only | Kawane, Zenodo 10.5281/zenodo.24816687; review VERIFIED (elliptic integral points; reviewer's routes independent of his constants) |
| $k\ge7$, $d>k$ | **OPEN** — first open length is $k=7$ | FC `research open`; Bloom open; no proof/counterexample found live |

### Danesh–Bianchetti three-site paper (the structural prior art)
Payam Danesh & Raoul Bianchetti, "Prime-Power Transport and a Three-Site
Reduction", *Int. J. Math. Trends Technol.* 72(9), 1–33, Sep 2026,
DOI 10.14445/22315373/IJMTT-V72I9P101,
https://ijmttjournal.org/public/assets/volume-72/issue-9/IJMTT-V72I9P101.pdf
(mirror: https://www.academia.edu/179074778/Prime_Power_Transport_and_a_Three_Site_Reduction).
Received 11 Jul, accepted 10 Sep, published 28 Sep 2026.

Content to build on, not re-claim: defect normalization
$P_k(n)=\prod_{i\le k}(n+i)$, $D_k(n)=P_k(n)/M_k(n)=B_kE_k(n)$ with
$B_k=k!/\lambda_k$, $\lambda_k=\operatorname{lcm}(1..k)$, $E_k(n)\mid Q_k=\lambda_k/k$;
collision ⇒ $aP_k(m)=bP_k(n)$, coprime $a<b$, $ab\mid Q_k$, $P_k(n)P_k(m)=abR^2$;
exact carry formula for $E_k(n)$ (periodic mod $\lambda_k$, nested prime-power
carry bits); maximal prime powers form pairwise-coprime transport packets with
factorial residual budgets; quadratic Taylor lift ⇒ primitive progression,
reduced gap square-packs; finite irrational square-root spectrum ⇒ ≥3 active
sites for large collisions; adjacent + $k=3,4$ excluded; $k=5$ reduced to seven
genus-2 curves (bounded-height search only — explicitly does not exclude beyond
search height); gap/occupation bounds above. Remaining obstruction, in their
words: ≥3 active sites + moved transport packet.

Quality caveat: IJMTT is a low-tier venue and the paper is AI-era (2026);
treat its theorems as **written, checkable claims** to re-verify before building
a certified proof on them — but priority for the statements is theirs regardless.

## 3. Neighbours (bridges, not substitutes)

- **#678 (solved)**: infinitely many $m\ge n+k$, $k\ge3$ with $M(n,k)>M(m,k+1)$;
  strong form: ratio arbitrarily large for all large $k$. S. Cambie,
  "Resolution of an Erdős' problem on least common multiples", arXiv:2410.09138
  (2024), https://arxiv.org/abs/2410.09138v1 ; Bloom: https://www.erdosproblems.com/latex/678 .
  Formalized in Lean by Alexeev/Aristotle on PNT+ (FC `research solved`).
  Lesson for #677: non-monotonicity is extreme in the inequality direction, so
  no monotonicity/size argument alone closes equality; Cambie's smooth-block
  constructions are the shape a counterexample hunt must beat/exclude.
- **#961 (smooth runs)**: $f(k)$ = minimal $n$ so every $n$ consecutive integers
  $>k$ contain one divisible by a prime $>k$; i.e. longest $k$-smooth run.
  Sylvester–Schur $f(k)\le k$; Erdős $f(k)<3k/\log k$; Jutila / Ramachandra–Shorey
  $f(k)\ll \frac{\log\log\log k}{\log\log k}\frac{k}{\log k}$; conjectured
  $(\log k)^{O(1)}$. https://www.erdosproblems.com/961 (essentially #683).
  Bridge to #677: a collision forces every prime factor in both blocks
  $\le H=d+k-1$ (Danesh–Bianchetti collision bridge), so the later block is an
  $H$-smooth run of length $k$ above $H$ — #961-type bounds are exactly what
  force $d,n\gg k\log k$ (their (228)–(230), via Erdős's large-prime-divisor
  principle) and, with Baker–Harman–Pintz, $d\ge k^{3/2-o(1)}$.
- Also cited by Bloom: #686, #850 (consecutive-product ratios). Farhi–Kane,
  *Proc. AMS* 137 (2009), on lcm of consecutive integers (background).

## 4. Length 7: defect ratios, and the "14/5 threshold" flag

Defect computation (recomputed here, exact, computational label):
for $k=7$, $D_7(n)=P_7(n)/M_7(n)\in\{12,24,36,48,60,72,120,144,180,240,360,720\}$
(12 values; $B_7=12$, so $E_7(n)\in\{1,2,3,4,5,6,10,12,15,20,30,60\}$, $Q_7=60$).
A disjoint collision needs $P_7(m)/P_7(n)=E_7(m)/E_7(n)>1$, giving exactly
**22 defect ratios** $>1$:
$6/5,5/4,4/3,3/2,5/3,2,12/5,5/2,3,10/3,15/4,4,5,6,20/3,15/2,10,12,15,20,30,60$.
This finite-ratio reduction itself is Danesh–Bianchetti's normalization
($ab\mid Q_k$); enumerating the $k=7$ list is bookkeeping, not a new result.
The published cutoff is that the $k=5$ (genus-2) / $k=6$ (elliptic) curve
methods stop at $k=7$ (aiXiv packet above) — do not present "methods stop at 7"
or the 22-ratio list as original.

**14/5 threshold: source now located; outside claim, not certified here.**
The [length-seven handoff at a81ae3e2cba9c05200dad6be2e576f235a57fd03](https://github.com/T-Julsgaard/Erdos677/blob/a81ae3e2cba9c05200dad6be2e576f235a57fd03/src/research/handoffs/HANDOFF-LENGTH-SEVEN.txt)
reports that its rational-function approximation method has sharp threshold
14/5, and asks for an effective irrationality exponent below 14/5 for
(b/a)^(2/7). It attributes the obstruction to commit a0abcc7. The current
audit pins the accessible handoff, not the unavailable history behind that
short hash. It supplies no new cutoff by itself and leaves all 22 length-seven
tails open. This corrects the earlier search-negative statement; see
[SEVEN-PERIOD.md](SEVEN-PERIOD.md) for the scope of the new Lean reduction.

## 5. What is NOT original (do not re-claim)

1. $k\le6$ nonexistence (any subcase), overlapping-collision lists for $k=3,4,6$.
2. Adjacent case $d=k$ for all $k$; $m>5k$; location/gap bounds in §2.
3. Defect normalization $aP_k(m)=bP_k(n)$, $ab\mid Q_k$, carry formula,
   transport packets, three-site reduction, square-packing progression.
4. "Curve methods stop at length seven" and the $k=5$ seven-curve / $k=6$
   four-curve reductions with their ratio lists.
5. Different-length classifications vs $\ell=2$ for $k=3,4,6$ (Kawane).
6. #678 inequality/ratio results (Cambie); #961 smooth-run bounds.
7. Bounded searches with no disjoint collision (ranges in §2) — evidence only.
8. Thue–Siegel fixed-$k$ finiteness.

## 6. Narrowest open lemma (the flip target)

First open length, with all published reductions applied:

> **Lemma L7.** There are no $n,m$ with $m\ge n+7$ and
> $\operatorname{lcm}(n+1,\dots,n+7)=\operatorname{lcm}(m+1,\dots,m+7)$.
> Equivalently: for each of the 22 ratios $b/a$ in §4 (coprime, $ab\mid60$),
> the equation $aP_7(m)=bP_7(n)$ has no solution with $m\ge n+7$ that is
> carry-compatible ($E_7(m)/E_7(n)=b/a$) — and by Danesh–Bianchetti any
> solution must additionally satisfy $m>35$, $n\ge7$, $d=m-n>7$ (adjacent
> excluded), $m<5n$, and (for large scale) the ≥3-active-site + moved-packet
> configuration.

Proving L7 is genuine progress (first new length) but does **not** solve #677;
the full win needs uniform-in-$k$ nonexistence or one certified collision at
some $k\ge7$, $d\ge k$. Conversely a single certified collision at any
$k\ge7$ disproves the FC statement outright. Any claimed proof must, per Sven's
gate, be full/unconditional Lean (exit 0, standard axioms, exact FC statement)
to count as submission-ready; curve integral-point computations imported from
PARI/GP/Magma are CLAIM/written until their dependency closure is certified.
