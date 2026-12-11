# Defect-transport contradiction: isolation closes, bulk capacity bottles it

Status: **DRAFT — written proof + exact replay only.** No Lean certification
claimed for the full argument (the two new charging lemmas are Lean-filed
separately, see §6), no improved Erdős #30 bound asserted, no novelty
claim. Follows the PR #33 / PR #38 / PR #44 pattern. Source: Sven's brief,
Dec 10, 2026 (burner, transport-contradiction, Sven item #4). This note
does the two halves the brief demands and reports them separately: (a)
CLOSES, (b) FAILS with quantified margins. There is no contradiction
from short-to-bulk defect transport with current machinery.

## 0. Verdict

- **(a) ISOLATION COUNT AT SATURATION — CLOSED.** Saturation forces
  $\ge (1/4-o(1))q$ isolated short case-A classes, at any threshold
  $h = o(q)$: at least half the forced short defect transports to the
  bulk. This closes TRANSPORT-FLUX.md §5.3 item 4 (the pairing gate).
- **(b) REAL STRUCTURAL UPPER BOUND ON BULK PARTNERS — BOTTLED.**
  Every structural route caps the bulk at $\omega(q)$ or worse, against
  an injection of $(1/4-o(1))q$. The tightest cap — the seam-pair cap,
  $(1/2+o(1))q$ — fails by exactly a factor 2. The global $Z_B = P_B$
  balance was not used (per the brief, it does not count).
- **Net:** the transport route's remaining obstruction is exactly one
  lemma, the Bulk-Capacity Lemma (§4), which cannot follow from the
  current hypotheses (random-bulk count + finite data). No contradiction
  is claimed, and no Erdős #30 coefficient is improved.

## 1. Setting and premises (source + status)

Work at the matched modulus with the trimmed replacement $B$:
$|B| = q+1$, $v = q^2+q+1$, $B \subset [0, v-1]$ linear Sidon, joined
endpoint cluster $J$ of length $\ell = o(q^{3/2})$ with
$\ge (\sqrt2-o(1))\sqrt q$ marks, window $H$ with $\ell = o(H)$,
$H = o(q^{3/2})$ (LOCAL-DEFECT-BOUND.md §1).

| Premise | Source | Status |
|---|---|---|
| $P_B(H) \ge (1/2-o(1))q$ doubled classes below $H$ | LOCAL-DEFECT-BOUND.md (10f708e, PR #44) | written + exact replay |
| $P = T + 2Q$; involution swaps case-A $\leftrightarrow$ case-B/C; $A_s = C_s + A_{\ge H}$; $P_B(H) = 2C_s + A_{\ge H} + S_s$ | FOUR-MARK-PAIRING.md §§2–3, 5 (10f708e) | written + exact replay |
| $S_s = o(q)$ shared short classes | FOUR-MARK-PAIRING.md §4 (10f708e) | written + exact replay (uses strip counts + PR #40 §5(iii)) |
| Isolated short class injects to a distinct doubled class $d' \ge h$, $d' > d$ | DEFECT-TRANSPORT.md + DefectTransport.lean (eb65857) | Lean-checked, 4.35.0-rc2, standard axioms only |
| Variance identity; $Z_B = P_B$ at matched modulus | CYCLIC-DEFECTS.md §§2–3 (4a30d4f, PR #38) | written + exact replay |
| Missing classes escape microscopic scales: $Z_B(H) = o(q)$ | PR #40 §5 (RENEWAL-GAP-IDENTITY.md, 06d13b2) | written + exact replay |
| Cluster budget $\sum_i \alpha_i^2 \le 1$ | BULK-CLUSTER-BUDGET.md (e3c1f8a) | written + exact replay |
| Flux lower/upper bounds live in disjoint regimes; Uniform Insertion-Cost Lemma open; payback-distance open | TRANSPORT-FLUX.md §§4–5 (f875665) | written + exact replay (bounds cited, not re-proved) |
| Pinned HZ data: $a = 1.3225455746939083$, $b = 0.6721449458657326$, $\gamma = 0.942837379248193$, $\gamma - 2\sqrt2/3 = 2.83377e-05$, $\rho = 1.0081871160876235$ | cert_m128_L6_R8.json, erdos-30 @ 7a6e76d5 | pinned; re-checked as floats in replay §E |

Notation: a doubled class $d < H$ with four distinct realizing marks
has sorted quadruple $\ell < a < b < r$ with $(r-\ell)+(b-a) = v$.
Case A (nested) is the realizing pairing $\{ \ell, r \}$ outer,
$\{a, b\}$ inner, so $d = b-a$ and the partner is
$d' = \min(b-\ell, r-a) > d$. Isolation at threshold $h$ is
$a-\ell \ge h$ and $r-b \ge h$, i.e. (by `short_to_bulk`, eb65857)
$b-\ell \ge h$ and $r-a \ge h$.

## 2. (a) Isolation count at saturation — CLOSED

### 2.1 Theorem (isolation)

Under the hypotheses of §1, let $A_s$ be the number of case-A classes
with $d < H$. Then $A_s \ge (1/4-o(1))q$, and for every integer
$h \ge 1$ the number of isolated ones is at least $A_s - 2(h-1)$.
In particular, for any $h = o(q)$, the injection supplies
$\ge (1/4-o(1))q$ distinct doubled classes at scale $\ge h$
(at least half the forced short defect transports to the bulk).
With $h = \lfloor q^{1/2} \rfloor$: $\ge (1/4-o(1))q$ distinct bulk
partners at $d' \ge \sqrt q$.

### 2.2 Proof

**Step 1 — case-A count.** From §1,
$P_B(H) = 2C_s + A_{\ge H} + S_s$ with $S_s = o(q)$, and
$A_s = C_s + A_{\ge H}$, so
$A_s \ge (P_B(H) - S_s)/2 \ge (1/4-o(1))q$.

**Step 2 — Isolation Lemma (new).** Among case-A classes (at any
scale), the non-isolated ones number at most $2(h-1)$.

A case-A class is non-isolated iff $b-\ell < h$ or $r-a < h$ (both
cannot hold: they sum to $v$). Write $s = a-\ell \ge 1$; then
$b-\ell = d + s$ and $r-a = v-d-s$.

*Lemma (sum-uniqueness).* In a Sidon set, two distinct unordered
pairs of marks cannot have the same sum. Proof: pairs $\{p,q\}$,
$\{p',q'\}$, $p<q$, $p'<q'$, $p+q = p'+q'$, $\{p,q\} \ne \{p',q'\}$.
WLOG $p < p'$ (if $p = p'$ then $q = q'$). Then $q > q'$ and
$p'-p = q-q' > 0$, so $\{p,p'\}$ and $\{q',q\}$ are distinct pairs
($p < q'$, since $p < p' < q'$) with the same positive difference —
a Sidon violation. ∎

*Left hug* ($b-\ell < h$): then $s = a-\ell \in [1, h)$. Map the
class to its pair $(\ell, a)$. The map is injective: if two classes
$d_1 \ne d_2$ shared $(\ell, a) = (y, x)$, their pairs
$\{b_1, r_1\}$, $\{b_2, r_2\}$ (with $b_i = x+d_i \in B$,
$r_i = y+v-d_i \in B$, $b_i < r_i$) would be distinct pairs
($b_1 \ne b_2$; the set-equality $b_1 = r_2$, $r_1 = b_2$ would give
$b_2 < b_1 < r_1 = b_2$) with the same sum $x+y+v$ — contradicting
sum-uniqueness. There are at most $h-1$ pairs with difference in
$[1, h)$ (one per difference value, Sidon), so left-non-isolated
classes number $\le h-1$.

*Right hug* ($r-a < h$): then $t = r-a \in [1, h)$. Map the class to
its pair $(a, r) = (x, w)$. The map is injective, now by
*differences*, not sums: if $d_1 < d_2$ shared $(x, w)$, then
$b_i = x+d_i \in B$ and $y_i = w-v+d_i \in B$, so
$\{x+d_1, x+d_2\}$ and $\{w-v+d_1, w-v+d_2\}$ are two pairs of
$B$-marks with the same positive difference $d_2-d_1$, and they are
distinct as sets (their minima differ: $x+d_1 = w-v+d_1$ would need
$w = x+v$, impossible as $w < v \le x+v$) — a Sidon violation.
Hence right-non-isolated classes number $\le h-1$.

The asymmetry is genuine: the right-hand sums $b_i + y_i =
x+w-v+2d_i$ depend on $d_i$, so sums cannot work on the right;
the left-hand differences can coincide in principle, so differences
need an extra order check on the left. Sums on the left,
differences on the right, is the clean split.

Total non-isolated $\le 2(h-1)$, so isolated $\ge A_s - 2(h-1)$. ∎

**Step 3 — injection.** Each isolated short case-A class injects
(eb65857, `short_to_bulk` + `bulk_class_injective`) to a distinct
doubled class $d' = \min(b-\ell, r-a) \ge h$ with $d' > d$. Hence
$\ge (1/4-o(1))q - 2(h-1)$ distinct bulk partners at scale $\ge h$;
for $h = o(q)$ this is $(1/4-o(1))q$. ∎

### 2.3 Why the count is tight, and what it does not need

The bound $2(h-1)$ is exact and scale-free: it uses only Sidon
uniqueness and sum-uniqueness, no cluster hypothesis, no window
regime. It is also essentially sharp as a charging statement: there
are exactly $h-1$ close-pair slots per side, and the replay (§5)
finds the bound satisfied with slack at every $h$ — at $h = 1$ it
says non-isolated $= 0$ (both crossings are $\ge 2$), which is
exact. The count does not need the macroscopic split of
FOUR-MARK-PAIRING §5 (partners $\ge \eta v$): the threshold $h$
sits far below $H$, so the shoulder-pair obstruction that bottles
the macroscopic split never arises — the only escape from isolation
is a close pair, and there are $< h$ of those per side.

## 3. (b) Bulk-capacity audit — BOTTLED

The injection supplies $I \ge (1/4-o(1))q$ distinct doubled classes
at scale $\ge h$ ($h = o(q)$, e.g. $h = \lfloor\sqrt q\rfloor$).
A contradiction needs a structural upper bound on how many doubled
classes can live at or above $h$ that is $< I$. Six routes were
tried; none closes. The global $Z_B = P_B$ balance is not used.

### 3.1 (B1) Window-variance upper bound — fails by $H/q \to \infty$

*Lemma (variance upper bound, exact, matched modulus).* For Sidon
$B$, $|B| = m$, $v = m(m-1)+1$, every $1 \le H \le (v+1)/2$:
$\mathrm{Defect}_H(B) := \sum_{d<H}(H-d)(r_B(d)-1) \le (H^2-H)/2$.
Proof: $\sum_c X_c^2 = mH + 2\sum_{d<H}(H-d)r_B(d)$
(CYCLIC-DEFECTS §3) and $r_B(d) \le 2$ give
$\sum_c X_c^2 \le mH + H(H-1)$; centering and the variance identity
give $2\,\mathrm{Defect}_H \le H^2 - H$. ∎

*Lemma (cluster length).* $\ell \ge (1/2-o(1))q$. Proof: $J$
splits into left/right pieces with $k_L + k_R \ge
(\sqrt2-o(1))\sqrt q$ marks; their internal differences are
$\binom{k_L}{2} + \binom{k_R}{2}$ distinct positive integers in
$[1, \ell-1]$, minimized at the equal split $\approx k^2/4 \ge
(1/2-o(1))q$. ∎

*Corollary (short-bulk cap).* The number of doubled classes in
$[h, \lfloor H/2 \rfloor]$ is at most $H + 2h + o(q)$. Proof:
$\mathrm{Defect}_H \ge -hH + D - M$, where $D, M$ are the weighted
doubled/missing sums on $[h, H)$; $M \le H \cdot Z_B(H) = o(qH)$
(PR #40 §5); each doubled $d \le H/2$ contributes $(H-d) \ge H/2$
to $D$; divide by $H/2$ and use the lemma. ∎

Since $H = \omega(\ell) = \omega(q)$, the cap is
$(1+o(1))H = \omega(q)$ against $I = (1/4-o(1))q$:
cap/injected $\ge 4H/q \to \infty$. Above $H$ there is no variance
cap at all: the same argument at window $W$ needs $Z_B(W) = o(q)$,
which holds only microscopically, and the trivial cap there is
$\Theta(q^2)$. Route B1 fails at every scale.

### 3.2 (B2) Cluster budget — wrong direction

$\sum_i \alpha_i^2 \le 1$ constrains *mark* clusters, not doubled
classes. The injected partners' middle pairs are spread over the
bulk (FOUR-MARK-PAIRING §6: average $O(1)$ short classes per middle
point, capacity ample); no third cluster is forced. Worse, the
equality case of the budget forces the middle to realize nearly
*every* short distance (BULK-CLUSTER-BUDGET.md, "Equality forces
the middle to fill the holes") — which pushes toward *more* doubled
classes, not fewer. No bound; the sign is wrong.

### 3.3 (B3) Packing / counting — $\Theta(q^2)$, strips already absorb

Trivially $\#\{d \ge h : r_B(d) = 2\} \le \binom{m}{2} = \Theta(q^2)$.
Sharper, the strip-pair budget of FOUR-MARK-PAIRING §5: each strip
holds $\Theta(\sqrt q)$ marks, hence $(1/4+o(1))q$ pairs per side —
already $\ge I$ on one side alone. Packing cannot see below $q$.

### 3.4 (B4) Singer-edit upper bound and $W_1$/payback — disjoint regimes

TRANSPORT-FLUX.md §5 already bottles this: the upper bound
(UB-1/UB-2) lives subcritically ($k \le (1/16-o(1))m$), saturation
forces the repair out of that regime, and the bridge is the open
Uniform Insertion-Cost Lemma. The injection does not price the
payback either: it constrains the shape of $\eta^+$ (short collision
mass forces bulk collision mass), but the holes that pay for it can
sit just above $H$, so $W_1 = \sum_t |J(t)|$ stays $\sim (1/2)mH$
(LB-1) — each injected partner at $d' < H$ adds at most $H$ to
$\sum_{t<H} J(t)$, for a total of at most $A_s \cdot H \le
(1/2+o(1))qH$ (seam cap, §3.6): the same order as LB-1 itself, no
new scale. The payback-distance lower bound (TRANSPORT-FLUX §5.3
item 2) stays open.

### 3.5 (B5) Bulk sparsity — $O(q^{3/2})$

PR #40 §5(iii) says intervals of width $O(H)$ hold $o(\sqrt q)$
middle marks, so the number of pairs with difference $< H$ is at
most $m \cdot O(\sqrt q) = O(q^{3/2})$, and
$\#\text{doubled}[h, H) \le \#\text{short pairs} = O(q^{3/2}) \gg
q/4$. Sparsity caps the short-pair count, not the doubled count,
and even the short-pair cap is a factor $\sqrt q$ too big.

### 3.6 (B6) Seam-pair cap — tightest, fails by exactly a factor 2

*Lemma (seam-pair cap).* $A_s \le k_L \cdot k_R$, where
$k_L = |B \cap [0,H)|$, $k_R = |B \cap (v-H, v)|$.
Proof: a short case-A quadruple has inner length $s = b-a < v/2$
(since $(r-\ell) > s$ and $(r-\ell)+s = v$), and $s < H$, so its
outer pair $\{\ell, r\}$ has difference $v-s > v-H$ — a seam pair
($\ell \in [0,H)$, $r \in (v-H,v)$). The map quadruple $\mapsto$
outer pair is injective (the inner pair realizing
$d = v-(r-\ell)$ is unique by Sidon). The "flipped" kind
($s > v-H$) is impossible: it would need $v-H < r-\ell < H$, i.e.
$v < 2H$. ∎

Asymptotically $k_L = k_R = (1/\sqrt2+o(1))\sqrt q$ (cluster profile
+ PR #40 §5(iii)), so $k_L k_R = (1/2+o(1))q$ — exactly twice the
injected $(1/4-o(1))q$. The injected partners are one case-B/C
class per isolated short-middle quadruple, so they live inside a
$(1/2+o(1))q$ budget that is twice their number. This is the
closest any structural route comes, and it still fails by a factor
of 2. Sharpening it would need a bound on *which* seam pairs can
serve as outer pairs of isolated quadruples — i.e. a statement
about where the $d$-pairs sit relative to the seam intervals —
which is itself unproved and is the same kind of missing lemma as
§4.

## 4. The missing lemma (exact statement)

**Bulk-Capacity Lemma (open).** Under the saturation hypotheses of
§1, for any $h = o(q)$,
$\#\{d \ge h : r_B(d) = 2\} \le (1/4-c)q$ for some absolute $c > 0$.

This lemma, combined with §2, would close the contradiction
($I \ge (1/4-o(1))q$ injected partners cannot fit in a
$(1/4-c)q$ bulk). It cannot follow from the current hypotheses:
a generic bulk satisfying all of them (Sidon + cluster + bulk
sparsity PR #40 §5(iii)) carries $\Theta(q^2)$ doubled classes by
the birthday-paradox count — a random difference set of density
$1/2$ doubles $\sim 1/4$ of the classes — so any proof of a
$< q/4$ cap must use a genuinely new bulk hypothesis. Candidates
for what would supply it: (i) the Uniform Insertion-Cost Lemma
(TRANSPORT-FLUX §5.3 item 1), if it caps the repair's ability to
create bulk doubled classes; (ii) a bulk near-Singer statement
(the bulk's difference set has $o(q)$ collisions); (iii) a
payback-distance lower bound (item 2) combined with the flux
balance. None is proved; (ii) is false for a generic bulk, so it
would have to be a theorem about *saturating* bulks specifically,
not about Sidon sets with a cluster.

## 5. Replay (exact)

`defect-transport-contradiction-replay.mjs` (Node stdlib only,
~5 s, exit 0; full output in
`defect-transport-contradiction-run.log`).

- **(A) Exhaustive, odd $v \le 19$:** 10,262 nonempty linear Sidon
  sets; 9,744 doubled classes; 1,638 case-A classes; 60,455
  mark-pairs checked for sum-uniqueness. Left/right charging
  injective, non-isolated $\le 2(h-1)$ exact at $h = 1,\dots,5$,
  short ($d < H$, $H = \lfloor v/4 \rfloor$) and all-scale.
- **(B) Fixtures** ($H = \lfloor v/4 \rfloor$, $h = \lfloor\sqrt q\rfloor$):

  | fixture | $P_B(H)$ $S_s$ $C_s$ $A_s$ | iso / nonIso | injected | bulk $\ge h$ | varCap $[h,H/2]$ | seamCap |
  |---|---|---|---|---|---|---|
  | conc $q=4$ | 2 1 0 1 | 1 / 0 | 1 | 2 | $0 \le 5$ | 4 |
  | conc $q=5$ | 3 2 0 1 | 1 / 0 | 1 | 3 | $1 \le 8$ | 4 |
  | conc $q=7$ | 6 2 2 2 | 2 / 0 | 2 | 8 | $5 \le 16$ | 9 |
  | Singer $q=7$ | 0 0 0 0 | 0 / 0 | 0 | 0 | $0 \le 4$ | 6 |

  Bulk capacity exceeds injected by $2\times$–$4\times$ even at
  $q \le 7$; the variance cap exceeds it by $5\times$–$8\times$.
- **(C) Larger-$q$ concentrated sets** (strip-first scan-greedy +
  swap repair, 5 per $q$; $H = \lfloor q \ln q \rfloor$,
  $h = \lfloor\sqrt q\rfloor$; dichotomy, involution, variance cap,
  seam cap all checked exact per set):

  | $q$ | min bulk/injected | min varCap/injected | min seamCap/injected |
  |---|---|---|---|
  | 11 | 3.20 | 3.00 | 2.40 |
  | 13 | 4.00 | 4.75 | 3.00 |
  | 16 | 3.57 | 3.43 | 2.57 |

  Non-isolated $= 0$ in all 15 sets (iso $= A_s$ everywhere): at
  finite $q$ the isolation is total, far inside the $2(h-1)$ bound.
  The bulk holds $13$–$33$ doubled classes at $\ge h$ against
  $3$–$7$ injected.
- **(D) Variance components (exact, matched modulus):** variance
  identity, $\sum_c X_c^2 = mH + 2\sum_{d<H}(H-d)r_B(d)$, and
  $\mathrm{Defect}_H \le (H^2-H)/2$ exact on all fixtures.
- **(E) Asymptotic (b) failure** ($H = q\ln q$, $h = \sqrt q$):
  cap/injected $\sim 4\ln q$ ($19.2$ at $q=100$, $36.9$ at $10^4$,
  $55.3$ at $10^6$); strip-pair capacity per side $\sim q/4$,
  i.e. ratio $1$ per side against injected $q/4$; trivial cap
  $q^2/4$. Pinned HZ values re-checked as floats
  ($\gamma = 0.942837379248193$, gap $2.833767e-05$,
  $\rho = 1.008187116087623$).
- **(F) Seam-pair cap:** $A_s \le k_L k_R$ checked exact in §B/§C;
  asymptotic ratio $(k_L k_R)/$injected $\to (q/2)/(q/4) = 2$.

A construction note from the replay: the first concentrated search
failed (0/5 at $q=11$ in 3000 tries) because strips of half-width
$q/2$ cannot hold 3 marks per side — two strips of $k$ marks need
$2\binom{k}{2}$ distinct internal differences in $[1, L]$, so
$L = q/2$ fails at $k = 3$ ($6 > 5$). Half-width $L = q$ works.
This is a search detail, not a mathematical claim.

## 6. Lean certification target

The two new charging lemmas are filed as
`DefectTransportIsolation.lean` (same standalone style as
`DefectTransport.lean`, Lean 4.35.0-rc2, `public import Lean` only,
no Mathlib): `sum_unique` (distinct mark-pairs cannot share a
sum), `left_charge_injective` (two case-A quadruples sharing
$(\ell, a)$ agree in $b, r$), `right_charge_injective` (two case-A
quadruples sharing $(a, r)$ agree in $b, \ell$). The finite counting
step ($\le h-1$ pairs per difference value, one pair per value by
Sidon) is elementary and is verified in replay §A, not formalized:
the Lean file certifies the injectivity core, not the counting
corollary. Build status: **CERTIFIED** — Lean 4.35.0-rc2, standalone
`lean -DwarningAsError=true DefectTransportIsolation.lean`, exit 0,
no errors, no warnings, no sorry; `#print axioms` gives
`[propext, Quot.sound]` (standard axioms only, no `Classical.choice`,
no `sorryAx`) for all four theorems (`int_trichotomy`,
`sum_unique`, `left_charge_injective`, `right_charge_injective`).
Build log: `DefectTransportIsolation-build.log`. (Two repair rounds
on the way: `lt_trichotomy` is Mathlib-only, so trichotomy is proved
from core tactics; two order hypotheses were unused — `omega`
closed the right-charging case from the other half of the Sidon
conjunction — and are underscore-prefixed.)

## 7. Sources and status

- (a) is a written proof + exact replay (Theorem §2.1, Lemma §2.2);
  it closes the pairing gate (TRANSPORT-FLUX §5.3 item 4). The
  isolation fraction is $\ge 1/2 - o(1)$ of the forced short defect.
- (b) is a bottled failure with six quantified routes (§3.1–§3.6);
  the tightest miss is the seam-pair cap, factor 2. The missing
  Bulk-Capacity Lemma (§4) cannot follow from current hypotheses.
- No improved Erdős #30 bound is asserted anywhere in this note.
  No Palomar submission. No flagged content processed (postprint
  PP-0008 clone, 1218 worktree, erdos-1168 clone untouched).
- House rules (AGENTS.md): every major claim records source and
  status (§1 table); the failed routes stay documented (§3); the
  theorem, the proof, and the open lemma are separated (§§2, 3, 4).
