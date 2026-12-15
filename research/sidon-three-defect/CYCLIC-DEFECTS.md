# Endpoint concentration forces macroscopic cyclic difference defects

DRAFT — written derivation, exact replay complete (see §8; coordinator
re-ran the replay firsthand before commit). Follows the PR #33 pattern:
written derivation + exact replay, NO Lean certification claimed, no
improved Erdős #30 bound asserted, no novelty claim. Source: Sven's
written derivation, Dec 10, 2026. Status per repo house rules: proof
sketch, not a formal proof.

## 0. Why defects, not deletion cardinality

The deletion→holes bridge is DEAD. Translations of a perfect cyclic
difference set give macroscopic replacement with ~zero short-distance
holes (§4 below), so deletion cardinality is not a measure of
difference-covering instability. The right invariant is intrinsic to
the replacement set itself: its cyclic difference defects.

## 1. Definitions

Fix $v$ odd. For a linear Sidon set $B\subset[0,v-1]$ (all positive
differences distinct) and $1\le d\le(v-1)/2$, define

$$r_B(d)=1_{d\in B-B}+1_{v-d\in B-B},$$

where $B-B$ is the set of **positive integer differences**
$\{b-a:b>a\text{ in }B\}$ of $B$ read in $[0,v-1]$. This reading is
load-bearing: with modular differences $B-B$ is symmetric, so
$r_B(d)\in\{0,2\}$ always, "Perfect ($r=1$)" never occurs, and the
counting identity of §2 fails — e.g. $D=\{0,1,3\}$, $v=7$, modular
reading gives $Z-P=-3$ against RHS $0$ (replay-verified). Each cyclic
class $\{d,v-d\}$ is Missing ($r=0$), Perfect ($r=1$), or Duplicated
($r=2$). Let $Z_B$ count missing classes, $P_B$ duplicated classes.

The setting for the theorem is a cardinality-preserving replacement
at the matched modulus: $|B|=m$, $v=m(m-1)+1$ (the modulus of the
perfect core being replaced). Other cardinalities use the general
defect-balance identity of §2; the missing-class bound of §5 assumes
$|B|=m$.

## 2. Counting identity (defect balance)

**Lemma.** For Sidon $B$ with $|B|=m$,

$$Z_B-P_B=(v-1)/2-\binom{m}{2}.$$

*Proof.* $\sum_d r_B(d)$ counts distinct positive differences twice
over: the first indicator counts distinct differences in
$[1,(v-1)/2]$, the second counts distinct differences in
$[(v+1)/2,v-1]$ via $d\mapsto v-d$. For Sidon $B$ the number of
distinct positive differences is exactly $\binom{m}{2}$ (one per
unordered pair). Also $\sum_d r_B(d)=2P_B+(\text{#perfect})$, and
$\text{#perfect}=(v-1)/2-Z_B-P_B$. Hence
$\binom{m}{2}=(v-1)/2+P_B-Z_B$. ∎

**Corollary.** At the matched modulus $v=m(m-1)+1$,
$(v-1)/2=\binom{m}{2}$, so $Z_B=P_B$: every duplicated class is paid
for by a missing class.

*Remark.* For non-Sidon $B$, distinct positive differences number
$<\binom{m}{2}$, so the identity becomes the inequality
$Z_B-P_B\ge(v-1)/2-\binom{m}{2}$. (Replay to confirm.)

## 3. Generalized window variance

Let $X_c=|B\cap[c,c+H-1]|$ cyclically, $c\in\mathbb Z/v$,
$m=|B|$, $1\le H\le(v+1)/2$.

**Lemma.** For Sidon $B$,

$$\sum_c(X_c-mH/v)^2
  =(m-1)H(1-H/v)+H^2\!\left[1-\frac{m^2-m+1}{v}\right]
  +2\sum_{d=1}^{H-1}(H-d)(r_B(d)-1).$$

In particular, at the matched modulus $v=m(m-1)+1$ the middle term
vanishes and the identity is

$$\sum_c(X_c-mH/v)^2=(m-1)H(1-H/v)+2\sum_{d=1}^{H-1}(H-d)(r_B(d)-1).$$

*Proof.* $\sum_c X_c=mH$. For the square,
$\sum_c X_c^2=\sum_{x,y\in B}N(x,y)$ where $N(x,y)$ is the number of
length-$H$ cyclic windows containing both $x$ and $y$. For $x=y$,
$N=H$. For $x\ne y$ with cyclic class $d$ (and $H\le(v+1)/2$),
$N(x,y)=(H-d)^+$: a window contains both points iff it contains the
shorter arc between them. Each unordered pair contributes
$2(H-d)^+$ (both orderings). For Sidon $B$ the number of pairs in
class $d$ is exactly $r_B(d)$ ($r=2$ means one pair with difference
$d$ and one with difference $v-d$). Hence
$\sum_c X_c^2=mH+2\sum_{d<H}(H-d)r_B(d)$. Centering,
$\sum_c(X_c-mH/v)^2=\sum_c X_c^2-m^2H^2/v$, and writing
$r_B(d)=1+(r_B(d)-1)$ with $2\sum_{d<H}(H-d)=H(H-1)$ gives the
general form; the middle term is
$mH+H(H-1)-m^2H^2/v-(m-1)H(1-H/v)=H^2[1-(m^2-m+1)/v]$. ∎

*Check.* For a perfect difference set ($r_B\equiv1$, $m=q+1$,
$v=q^2+q+1$) the defect term vanishes and the identity reduces to
PR #34's exact circular variance $\sum_t(X_h(t)-(q+1)h/v)^2=
qh(1-h/v)$. (Replay to confirm on fixtures.)

## 4. The bridge is dead: translations

**Proposition (counterexample).** Let $D$ be perfect cyclic,
$|D|=m$, $v=m(m-1)+1$, and $B_t=D+t$ for $t\ne0$. Then
$|D\setminus B_t|=m-1$ (almost the entire core replaced) yet, with
$L_t(h)=\#\{1\le d\le h:d\notin(B_t-B_t)\}$,

$$\frac1v\sum_t L_t(h)=\frac{h(h+1)}{2v},$$

so for any fixed $C$ there is a nonzero $t$ with
$|D\setminus B_t|=m-1$ AND $L_t(\lfloor Cm\rfloor)=O_C(1)$ (and by
monotonicity at every smaller scale).

*Proof.* For fixed $d$, perfection gives a unique unordered pair
$\{p,p+d\}\subset D$ of cyclic difference $d$. The integer difference
$d$ is realized in $B_t$ iff this pair does not wrap the cut, i.e.
iff $t\notin I_d$ for a single cyclic interval $I_d$ of length $d$
(the cut positions between $p$ and $p+d$). Hence
$\#\{t:d\notin(B_t-B_t)\}=d$, and summing over $d\le h$ gives
$\sum_t L_t(h)=h(h+1)/2$. The average over nonzero $t$ is
$h(h+1)/(2(v-1))$; with $h=\lfloor Cm\rfloor$ and $v\approx m^2$
this is $O_C(1)$, so some nonzero $t$ attains it. And
$|D\cap(D+t)|=1$ for $t\ne0$ by perfection (exactly one ordered pair
with difference $t$), so $|D\setminus B_t|=m-1$. ∎

This does not contradict PR #33: the translated core still obeys the
native endpoint concentration obstruction. It kills only the
unrestricted deletion→holes implication.

## 5. Endpoint concentration forces macroscopic defects

**Theorem (candidate).** Let $B$ be a linear Sidon set with $|B|=m$
at the matched modulus $v=m(m-1)+1$. Suppose $B$ has an endpoint
neighborhood — a cyclic interval $J$ of length $\ell$ — containing
at least $(\sqrt2-o(1))\sqrt m$ points of $B$ (the two-strip profile
of the boundary-renewal inverse theorem, the two strips glued across
the cut). Then

$$P_B\ge(1/2-o(1))m,\qquad Z_B\ge(1/2-o(1))m.$$

*Proof.* Choose a window scale $m\ll H\ll m^{3/2}$ with
$\ell\ll H$ (possible since $\ell=o(m^{3/2})$: the strips have width
$o(m^{3/2})$). The $H-\ell+1$ windows containing $J$ each satisfy
$X_c\ge(\sqrt2-o(1))\sqrt m$, while the mean is
$\mu=mH/v\approx H/m=o(\sqrt m)$ (using $H\ll m^{3/2}$). Hence their
contribution to the variance is at least
$(H-\ell+1)((\sqrt2-o(1))\sqrt m-\mu)^2\ge(2-o(1))mH$. The variance
identity (§3, matched modulus) gives

$$(m-1)H(1-H/v)+2\sum_{d<H}(H-d)(r_B(d)-1)\ge(2-o(1))mH,$$

and $(m-1)H(1-H/v)=(1+o(1))mH$, so

$$\sum_{d=1}^{H-1}(H-d)(r_B(d)-1)\ge(1/2-o(1))mH.$$

Since $r_B(d)-1\le1$ with equality only for duplicated classes,
the left side is at most $\sum_{\text{dup}}(H-d)\le H\cdot P_B$.
Thus $P_B\ge(1/2-o(1))m$, and $Z_B=P_B$ by §2. ∎

*Interpretation.* Endpoint concentration forces at least half a
core's worth of missing cyclic difference classes. The defect is
macroscopic in the core size, not a boundary effect.

## 6. What this does and does not do

- It replaces the dead deletion-cardinality bridge with an intrinsic
  invariant: a replacement attaining the endpoint profile must carry
  $\Omega(m)$ missing cyclic difference classes.
- It does NOT by itself give short integer-distance holes: a missing
  cyclic class guarantees both $d$ and $v-d$ absent, but not that $d$
  is in the short-distance regime the three-defect model needs. That
  is the remaining bridge (defect localization), or it is bypassed
  by inverse saturation (see below).
- It does NOT give an improved Erdős #30 coefficient. No such bound
  is asserted here.
- The missing-class bound assumes cardinality-preserving replacement
  ($|B|=m$) and an endpoint neighborhood of the stated length.
  Other cardinalities use the general defect-balance identity of §2.

## 7. Next: the two routes (inverse saturation priority)

(a) **Defect localization:** prove the missing cyclic classes cannot
all escape the short-distance scales ($\exists h$:
$\mathrm{holes}(h)=\Omega(m)$).
(b) **Inverse saturation (PRIORITY):** prove the three-defect
saturation hypotheses ($N^{1/4}D\to0$, $N^{1/4}V\to0$,
$N^{-1/4}B\to0$ for a sequence with $c_N\to\sqrt{ab}$) imply a bound
contradicting $P_B,Z_B\ge(1/2-o(1))m$ directly — this may eliminate
the localization problem entirely. The precise open question is
pinned in `VARIABLE-CUT-PIN.md` (the HZ endpoint weight system $Q$
comparison; the HZ-native endpoint-profile transfer; the optimized
$(a,b)$). HZ baseline: $a\approx1.2731624$, $b\approx0.6991868$,
$\sqrt{ab}\approx0.9434926$.

## 8. Replay

`cyclic-defect-replay.mjs` (computation child, run Dec 10; coordinator
re-ran it firsthand before commit — outputs match): counting identity
$Z_B-P_B$ on Sidon and non-Sidon fixtures; variance identity with
defect term on matched-modulus ($v=m(m-1)+1$) and unmatched-modulus
fixtures (correction term $H^2[1-(m^2-m+1)/v]$); translation average
$(1/v)\sum_t L_t(h)=h(h+1)/(2v)$ on perfect fixtures $v=7,13,21,31,57,73$;
variance-doubling computation on endpoint-concentrated Sidon sets
found by search (defect term $\ge(1/2-o(1))mH$, $P_B/m$, $Z_B/m$ vs
plain Singer cores). Full tables in `cyclic-defect-results.md`; raw
output in `cyclic-defect-run.log`.

Observed output (all pass):
- PR #34 replay (extracted verbatim, `pr34-replay-extracted.py`):
  `{'variance': 129, 'single cluster': 115827, 'joint cluster': 6450,
  'cut/edit': 61627}`, total 184,033 — exact match with the note.
- Frobenius replay (commit `e4b47f8`, run firsthand):
  `{overlap: 380313, packing: 191817, controls: 20727}` — exact match.
- (a) Counting identity: exact on Sidon $B$ in 402/402 cases;
  inequality $Z_B-P_B\ge(v-1)/2-\binom{|B|}{2}$ (strict) on non-Sidon
  $B$ in 94/94 cases. Integer-difference reading required (§1).
- (b) Variance identity: exact at matched modulus in 112/112 cases;
  at unmatched modulus the stated form fails by exactly the §3
  correction term, verified in 704/704 cases.
- (c) Translation average: exact in 35/35 cases; $\min_{t\ne0}
  L_t(\lfloor Cm\rfloor)=0$ for $C=1$ at all $q$ and $C=2$ at $q\ge7$.
- (d)/(3a) Inverse saturation: concentrated Sidon sets carry
  defect/$(mH)\ge0.50$ (up to 0.83–0.86 constrained at $q=7$,
  1.07 unconstrained at $q=4$) vs exactly 0 for Singer cores, with
  $P_B/m,Z_B/m\ge0.60$ at $q=4,5,7$ for $|B|=m$ ($q=7$ gives 1.125).
  Best $|B|=m$ sets: $q=4$ {0,1,5,17,20}; $q=5$ {0,2,7,11,29,30};
  $q=7$ {0,2,7,25,39,52,55,56}. Caveats: the $H$ window barely
  separates from $m$ at these $q$; concentrated sets are best-found
  by search, not proved maximal; $q=2,3$ degenerate.
- (3b)/Frobenius gap: NOT visible at computable $q$ — $\sup/\sqrt q>1$
  at every $q\le13$ (up to 2.12), $M_q(s)/\sqrt q$ flat ~1.0–1.5 at
  $s\le q^{5/4}$ with no trend toward $1/\sqrt2$ or toward 0. The
  asymptotic theorems are not contradicted (their $o(1)$ terms are
  not small at $q\le16$), but the data gives no finite-$q$ evidence
  for them. The climb back to ratio $\ge1$ at $s\approx q^{3/2}$ is
  confirmed (2.00 at $q=16$).
  **Correction (Dec 10):** the scan above mixes characteristics
  ($q=2..13$ primes; Frobenius ladder mixes p=2 rows with p=3,5,7
  rows), so it does NOT test the fixed-characteristic Frobenius
  asymptotic. Re-done with the characteristic fixed
  (`frobenius-fixed-char-scan.mjs`): p=2 to $q=32$, p=3 to $q=27$,
  p=5 to $q=25$ — same qualitative outcome per characteristic
  (flat ~1.0–1.8 at $s\le q^{5/4}$, no trend toward $1/\sqrt2$ or
  toward 0; climb to 2.00–2.20 at $s=q^{3/2}$). The gap, if real,
  emerges only at larger $q$ AND only in fixed characteristic.
  Full table in `cyclic-defect-results.md`.
- Extension obstruction: exact BigInt table — the $(s,t,H)$
  two-scale squeeze is feasible exactly below the predicted
  thresholds ($\alpha<5/4$ for $J=2$, $\alpha<1+1/(2J)$ generally)
  and empty at/above them ($\alpha=5/4$ has an empty interval at all
  $q\le2^{22}$); $H$-margins push feasibility to much larger $q$.

Reproduction: `node cyclic-defect-replay.mjs` (~5 s);
`python3 pr34-replay-extracted.py`; Frobenius replay from commit
`e4b47f8` as in `cyclic-defect-results.md`.
