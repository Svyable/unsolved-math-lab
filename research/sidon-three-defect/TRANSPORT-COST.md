# Transport filling-cost contradiction (Method 8): the two bounds, with numbers

Status: **DRAFT — written proof + exact replay only.** No Lean certification
claimed for the full argument (the two new finite lemmas are filed
separately as `TransportCost.lean`, see §7), no improved Erdős #30 bound
asserted, no novelty claim. Follows the PR #33 / PR #38 / PR #44 pattern.
Source: Sven's brief, Dec 10, 2026 (burner, backward method 8). This note
does the two halves the brief demands and reports them separately: (a) the
minimum filling cost required by endpoint geometry, with a NEW second term
(the payback triangle, §2); (b) the filling cost permitted by subcritical
Singer edits, in the same units at the same scales (§3). The comparison
(§4) is the verdict: **required < permitted, in both unit systems, with
the gap quantified — so no contradiction follows.** The exact obstructions
are named in §5. One sub-result is CLOSED: the UB-2 charging route can
never exclude, by pigeonhole (§3.3).

## 0. Verdict

- **(a) REQUIRED — COMPUTED, with a new term.** For the matched-cardinality
  trimmed replacement $B$ of a hypothetical saturating sequence, with
  $m = |B| = q+1$, $v = q^2+q+1$, $T = (v-1)/2$, window $\ell = o(H)$,
  $H = o(q^{3/2})$:
  $$F(B) := \sum_{t=1}^{T} |J(t)| \ge (1/2-o(1))\cdot mH + (1/8-o(1))\cdot q^2.$$
  The first term is LB-1 (local bound + Abel, cited). The second term is
  the **payback triangle** (new here, §2.1): the plateau flux
  $J \ge (1/2-o(1))q$ at the window edge must return to $0$ at $T$ with
  steps $\ge -1$, costing at least $p(p+1)/2 \ge (1/8-o(1))q^2$ above the
  window. At $H = q\ln q$: $F_{\mathrm{req}} \ge (1/2-o(1))q^2\ln q +
  (1/8-o(1))q^2$. The payback position is free, so the true $F(B)$ lies
  between this minimum and the far-payback value $\sim q^3/4$ — a factor
  $q/(2\ln q)$ of open range (§2.3). The triangle lemma itself is verified
  exactly on all 10,262 Sidon sets at odd $v \le 19$ (10,384 checks).
- **(b) PERMITTED — COMPUTED, exceeds (a) at every scale.**
  In $\Delta_H$ units (UB-1, unconditional): the cap drops below the
  required $1/2$ only for $k < k^* = (\sqrt2-1)\sqrt m/2 \approx
  0.2071\sqrt m$, but saturation forces $k \ge m/16$ — a factor
  $0.3018\sqrt m \to \infty$ apart. At forced $k$ the UB-1 cap is
  $\sqrt m/8 + m/128$, exceeding the required $1/2$ by $\sqrt m/4 +
  m/64$. In $W_1$ units: the ONLY in-hand upper bound for repairs is
  the trivial counting cap $W_1 \le k(2m-k-1)T \approx q^4/16$ at
  $k = m/16$, exceeding $F_{\mathrm{req}}$ by $q^2/(8\ln q) \to \infty$.
  UB-2 (weighted charging) is vacuous as a hole-mass cap for EVERY charge
  map (pigeonhole, §3.3) and fails as a deletion floor by exactly one
  fiber ($L \le 7$ needed, $L \ge 8$ forced).
- **The 2.53% floor — VERIFIED FIRSTHAND (§6A).** The integrated
  single-insertion bound $d \ge ((5-2\sqrt6)/4-o(1))m$ reproduces exactly
  (constant, quadratic algebra, threshold integral, finite inequality on
  103 insertions across 5 Singer fixtures, all exact). But it sits BELOW
  the subcritical threshold $1/16 = 6.25\%$ by a factor $2.4747$ — it
  cannot push saturation out of the subcritical regime. The Uniform
  Insertion-Cost Lemma (open) is exactly the lemma that would.
- **Net:** the claim to test — required < permitted — is CONFIRMED, not
  falsified. The transport route produces no contradiction with current
  machinery. The remaining obstructions are exactly: (OB-1) UIL open;
  (OB-2) no $W_1$ cap for repairs (UB-1/Theorem 2 are signed-only);
  (OB-3) UB-2 closed by pigeonhole (no-go, not open); (OB-4) conversion
  (C2L) open (inherited from TRANSPORT-FLUX §5.3).

## 1. Setting and premises (source + status)

Work at the matched modulus with the trimmed replacement $B$:
$|B| = q+1$, $v = q^2+q+1$, $B \subset [0, v-1]$ linear Sidon, joined
endpoint cluster $J$ of length $\ell = o(q^{3/2})$ with
$\ge (\sqrt2-o(1))\sqrt q$ marks, window $H$ with $\ell = o(H)$,
$H = o(q^{3/2})$ (LOCAL-DEFECT-BOUND.md §1). Flux $J(t) =
\sum_{j\le t}\eta(j)$, $\eta = r_B - 1$, $F(B) = \sum_t |J(t)|$,
$W_1(\eta^+,\eta^-) = F(B)$ at matched cardinality (TRANSPORT-FLUX.md
§1, identity (2), replayed).

| Premise | Source | Status |
|---|---|---|
| $\mathrm{Defect}_H = \sum_{t<H} J(t)$ (Abel) | TRANSPORT-FLUX.md §2.1 | written + exact replay (19,102 checks there; 82,486 here, §6B) |
| $\mathrm{Defect}_H \ge (1/2-o(1))mH$ (LB-1) | LOCAL-DEFECT-BOUND.md (10f708e) | written + exact replay |
| $P_B(H) = (1/2+o(1))q$, $Z_B(H) = o(q)$ for $H = o(q^{3/2})$ | RENEWAL-GAP-IDENTITY.md §5 (06d13b2) | written + exact replay |
| $Z_B = P_B$ at matched modulus; $Z_B \ge (1/2-o(1))q$ | RENEWAL-GAP-IDENTITY.md §5 | written + exact replay |
| $\Delta_H \le 2k/\sqrt m + 2k^2/m$ (UB-1, Thm 1) | DEFECT-STABILITY.md §2 (c1b65de) | written + exact replay |
| $\sum_{a\in M} w(a) \le |D_{\mathrm{del}}|\cdot L\cdot H$ (UB-2) | `CyclicDefectEditStability.lean`, fc fork @ a3f9f40 | Lean-checked finite step; incidence $L$ an explicit hypothesis |
| Single-insertion floor $d \ge ((5-2\sqrt6)/4-o(1))m$ | INSERTION-INTEGRATED.md (f2ca19b) | written + replayed; **re-verified firsthand here, §6A** |
| Subcritical $k \le (1/16-o(1))m$; saturation forces $k \ge (1/16-o(1))m$ | DEFECT-STABILITY.md §1.2 (PR #33) | written + exact replay |
| $W_1$ identity (flux = monotone matching) | TRANSPORT-FLUX.md §1 | replayed; 333/333 balanced sets here, §6B |

Pinned HZ data (unchanged): $a = 1.3225455746939083$,
$b = 0.6721449458657326$, $\gamma = 0.942837379248193$,
$\gamma - 2\sqrt2/3 = 2.83377e-05$ (cert_m128_L6_R8.json, erdos-30 @
7a6e76d5).

## 2. (a) Minimum filling cost required by endpoint geometry

### 2.1 Theorem (required cost, with payback triangle)

Under the hypotheses of §1, for the matched-cardinality trimmed
replacement $B$,
$$F(B) \ge (1/2-o(1))\cdot mH + (1/8-o(1))\cdot q^2.$$

*Proof.* Two disjoint ranges, no double counting.
Below the window: $\sum_{t<H}|J(t)| \ge \sum_{t<H} J(t) =
\mathrm{Defect}_H \ge (1/2-o(1))mH$ (Abel + LB-1; the Abel sum runs
$t = 1,\dots,H-1$ inclusive).
At the window edge: $J(H-1) = P_B(H) - Z_B(H) \ge (1/2-o(1))q$
(local bound minus escape). Put $p = J(H-1)$; then $J(H) \ge p-1$.
Above the window: $J(T) = 0$ (matched cardinality) and each step drops
$J$ by at most $1$ ($\eta \ge -1$), so $J(H+s) \ge (p-1) - s$ for
$s \ge 0$, and $|J(t)| \ge J(t)$ while the right side is positive.
Hence
$$\sum_{t=H}^{H+p-1} |J(t)| \ge \sum_{s=0}^{p-2}((p-1)-s)
= (p-1)p/2 \ge (1/8-o(1))q^2.$$
The two ranges $[1,H-1]$ (Abel) and $[H, H+p)$ are disjoint, so the
terms add. ∎

The triangle term is new here: TRANSPORT-FLUX.md §4.1 stated only the
below-window LB-1. It is the minimum cost of returning the plateau flux
to zero — it assumes the payback holes sit immediately above $H$
(fastest descent, one missing class per step). Any spreading of the
payback increases $F(B)$; §2.3 prices the range.

*Scope.* The triangle term needs matched cardinality ($J(T) = 0$), i.e.
it applies to the trimmed replacement $B$, not to the untrimmed
saturating set $A$: for $A$, $J(T) \approx \gamma_0 q^{3/2} > 0$ (the
flux never pays back; partial-transport reading, TRANSPORT-FLUX §1.1).
LB-1 applies to both.

### 2.2 Finite checks (exact)

- Triangle lemma: 10,384 exact checks over all 10,262 nonempty linear
  Sidon sets at odd $v \le 19$ (every $H$, every $p = J(H) > 0$ with
  $H+p-1 \le T$). Zero failures.
- Abel identity: 82,486 exact checks (every window, every set).
- $W_1$ by flux equals $W_1$ by monotone matching on all 333 balanced
  sets — the $W_1$ code is validated against an independent computation.
- Concentrated fixtures (LOCAL-DEFECT-BOUND §6g), $H = \lfloor
  m^{1.25}\rfloor$:

  | fixture | $W_1$ | $P_B(H)$ | $Z_B(H)$ | $\mathrm{Defect}_H$ | $J(H-1)$ | above-$H$ cost | triangle |
  |---|---|---|---|---|---|---|---|
  | $q=4$ | 15 | 3 | 0 | 11 | 3 | 7 | 6 |
  | $q=5$ | 29 | 3 | 1 | 17 | 2 | 14 | 3 |
  | $q=7$ | 66 | 6 | 3 | 44 | 3 | 25 | 6 |

  The triangle bound holds exactly at every fixture (above $\ge$
  triangle). (The fixture check uses the standalone form, triangle
  from the edge value $J(H-1)$; the combined theorem (§2.1) uses the
  disjoint form from $H$, giving $(p-1)p/2$ — same leading term
  $(1/8)q^2$.) Honesty note: the asymptotic floor $(1/2)mH$ is NOT
  visible at $q \le 7$ ($\mathrm{Defect}_H = 44 < 52$ at $q=7$) — the
  $o(1)$ terms are large there, exactly as LOCAL-DEFECT-BOUND §6g
  records. What IS visible at finite $q$ is $P_B(H)/q = 0.75$–$0.86$,
  above the $1/2$ bar at every fixture, and the exact chain of
  inequalities. No finite-$q$ evidence against the asymptotic
  statement; no finite-$q$ proof of it either.

### 2.3 Asymptotic table (leading order, $o(1)$ dropped)

$F_{\mathrm{req}} = (1/2)mH + (1/8)q^2$; far-payback value adds
$(q/2)(T-H)$ for payback at the far end $T = (v-1)/2$.

| $q$ | $H = q\ln q$: $F_{\mathrm{req}}$ | triangle $q^2/8$ | far-payback $F$ | far/min | $H = q^{1.4}$: $F_{\mathrm{req}}$ |
|---|---|---|---|---|---|
| $10^2$ | $2.451\times10^4$ | $1.250\times10^3$ | $2.527\times10^5$ | $10.3\times$ | $3.311\times10^4$ |
| $10^4$ | $4.731\times10^8$ | $1.250\times10^7$ | $2.500\times10^{11}$ | $529\times$ | $2.003\times10^9$ |
| $10^6$ | $7.033\times10^{12}$ | $1.250\times10^{11}$ | $2.500\times10^{17}$ | $3.55\times10^4$ | $1.257\times10^{14}$ |

The payback position is the open unknown (TRANSPORT-FLUX §5.3 item 2);
it spans a factor $q/(2\ln q)$ in $F(B)$. The triangle term is the
minimum over payback positions; the far-payback value is the maximum
under the plateau constraint. Raising the minimum toward the far value
IS the payback-distance lemma — it is worth a factor $q/(2\ln q)$,
but even the far value does not by itself produce a contradiction,
because (b) exceeds it (§4).

## 3. (b) Filling cost permitted by subcritical Singer edits

### 3.1 UB-1 crossover (exact)

UB-1 caps $\Delta_H \le 2k/\sqrt m + 2k^2/m$. The cap drops below the
required $1/2$ iff
$$4k\sqrt m + 4k^2 < m \iff k < k^* := (\sqrt2-1)\sqrt m/2 \approx
0.2071\sqrt m$$
(exact solve: $4k^2 + 4k\sqrt m = m \iff (2k+\sqrt m)^2 = 2m$).
Saturation forces $k \ge m/16$. The edit-count gap:

| $q$ | $k^*$ (cap bites) | $k_{\mathrm{forced}} = m/16$ | ratio | UB-1 cap at forced $k$ | cap / required $1/2$ |
|---|---|---|---|---|---|
| $10^2$ | 2.08 | 6.3 | $3.0\times$ | 2.0 | $4.1\times$ |
| $10^4$ | 20.71 | 625.1 | $30.2\times$ | 90.6 | $181\times$ |
| $10^6$ | 207.11 | 62500.1 | $302\times$ | 7937.5 | $15875\times$ |

The ratio is $0.3018\sqrt m \to \infty$. At forced $k$ the cap is
$\sqrt m/8 + m/128$, exceeding the required $1/2$ by $\sqrt m/4 +
m/64$. Exact integer check at $m = 101$: the cap is $0.4772$ for $k=2$
($< 1/2$) and $0.7752$ for $k=3$ ($> 1/2$), bracketing $k^* = 2.08$.
UB-1 is vacuous at saturation scale, and the regime where it bites
($k \lesssim \sqrt m$) is disjoint from the saturation regime
($k \ge m/16$) — the mismatch DEFECT-STABILITY.md §2 already states;
here it is priced exactly.

### 3.2 $W_1$ counting cap (exact — the only in-hand $W_1$ bound for repairs)

*Lemma (changed classes).* A $k$-edit repair $B = (D\setminus K)\cup I$
changes at most $k(2m-k-1)$ cyclic classes: core pairs touching $K$
number $k(m-1) - \binom{k}{2}$; new pairs involving $I$ number
$k(m-k) + \binom{k}{2}$; the sum is $k(2m-k-1) \le 2km$. *Proof:* a
class changes only if its core realizing pair is broken (an endpoint
in $K$) or a new pair realizes it (involving $I$). ∎

*Corollary.* $|J(t)| \le \#\{\text{changed classes}\} \le k(2m-k-1)$
for all $t$ (each changed class contributes at most $1$ to $|J|$),
so $W_1(B) \le k(2m-k-1)T$. At $k = m/16$: $W_1 \lesssim q^4/16$.

| $q$ | counting cap $\approx q^4/16$ | $F_{\mathrm{req}}$ ($H=q\ln q$) | cap / required |
|---|---|---|---|
| $10^2$ | $6.206\times10^6$ | $2.451\times10^4$ | $253\times$ |
| $10^4$ | $6.056\times10^{14}$ | $4.731\times10^8$ | $1.28\times10^6$ |
| $10^6$ | $6.055\times10^{22}$ | $7.033\times10^{12}$ | $8.61\times10^9$ |

The ratio is $q^2/(8\ln q) \to \infty$. Verified exactly for $k=1$ on
all 27 single-swap repairs of Singer $q=7$: changed classes $\le 12
\le 2m-2 = 14$, $W_1 \le 56 \ll (2m-2)T = 392$ (mean $W_1 = 22.6$).
This counting cap is the ONLY in-hand $W_1$ upper bound for repairs:
UB-1 bounds the signed $\mathrm{Defect}_H$, not $\sum|J|$ — a repair
could in principle carry large $W_1$ with small $\mathrm{Defect}_H$
by oscillation (TRANSPORT-FLUX §3 disagreement 1). No in-hand bound
caps $W_1$ below the counting cap.

### 3.3 UB-2 vacuity and the one-fiber gap (exact — CLOSED, not open)

UB-2 says $\sum_{a\in M} w(a) \le |D_{\mathrm{del}}|\cdot L\cdot H$
for weights $w(a) \le H$ and a charge map $M \to D_{\mathrm{del}}$
with fibers $\le L$. Two exact observations kill it as an exclusion
route.

*Observation 1 (vacuity, any charge map).* Every missing class's core
realizing pair contains a deleted mark (else the pair would still
realize it in $B$), so the fibers partition $M$: $\max$ fiber $L \ge
\lceil Z_B/k\rceil \ge Z_B/k$, hence $kLH \ge Z_B H \ge \sum_{a\in M}
w(a)$ for any weights $w \le H$. UB-2 NEVER improves on the trivial
bound $\sum w \le Z_B H$. As a hole-mass cap it is vacuous by
pigeonhole — for every charge map, at every scale.

*Observation 2 (one-fiber gap, as a deletion floor).* With flat
weights ($w \equiv H$) the required weighted hole mass is $Z_B H \ge
(q/2)H$ (payback holes, §1), while a subcritical repair permits
$kLH \le (m/16)LH$. Required $>$ permitted iff $L < Z_B/k$, i.e.
asymptotically $L \le 7$. But the pigeonhole forces $L \ge
\lceil Z_B/k\rceil \ge 8$ for any subcritical saturating repair.
Exact integers (leading-order proxies $Z_{\min} = \lceil q/2\rceil$,
$k_{\max} = \lfloor m/16\rfloor$):

| $q$ | $Z_{\min}$ | $k_{\max}$ | forced $L \ge \lceil Z_{\min}/k_{\max}\rceil$ | needed $L \le$ | gap |
|---|---|---|---|---|---|
| $10^2$ | 50 | 6 | 9 | 8 | exactly 1 fiber |
| $10^4$ | 5000 | 625 | 8 | 7 | exactly 1 fiber |
| $10^6$ | 500000 | 62500 | 8 | 7 | exactly 1 fiber |

The charging route fails by exactly one fiber, at every scale — and
Observation 1 shows this is not a matter of finding a better charge
map: no charge map can beat the pigeonhole. The route is closed by
arithmetic. (With variance weights $w(a) = (H-a)_+$ it is worse: the
payback holes sit above $H$ where the weight is $0$, so UB-2 says
nothing about them at all.)

*Empirical fibers (natural charge map: missing class $\mapsto$ a
deleted mark in its core realizing pair).* Single-swap repairs of
Singer $q=7$ ($k=1$): $L_{\mathrm{emp}} = Z_B$, max $6$, mean $4.52$
over 27 repairs (trivial cap $2m-2 = 14$). Random multi-deletion
repairs at $q=7$: $k=2$, max fiber $6$, mean $3.83$ (40 valid);
$k=3$, max $4$, mean $3.38$ (8 valid in 4000 tries). The natural
map's fibers are macroscopic, as the pigeonhole requires; no uniform
small $L$ exists for it.

### 3.4 The 2.53% floor vs the 6.25% threshold

The written single-insertion floor (firsthand-verified, §6A) is
$d/m \ge (5-2\sqrt6)/4 = 0.025255$ ($2.526\%$). The subcritical
threshold is $1/16 = 0.0625$ ($6.25\%$). The floor is BELOW the
threshold by a factor $2.4747$ — a single insertion does not force a
repair out of the subcritical regime, and Lemma 3
(DEFECT-STABILITY.md §3, $k \ge \max_c \min K_1(c)$) only lifts the
floor to the worst single point, still $2.53\%$ in the written theory
(the deletion star lets one deletion serve many insertions' conflicts,
so costs do not add). The Uniform Insertion-Cost Lemma (open) is
exactly what would close this factor: it asserts every insertion
costs $\ge c_0 m$ with $c_0 > 1/16$. Empirical support (cited from
DEFECT-STABILITY.md §4.1, not recomputed here): mean
$\min K_1/m \approx 0.22$ flat in position and $q$, minima
$0.071$–$0.145$ at $q = 7$–$61$, all above $1/16$. The written floor
is $2.47\times$ short of what UIL needs; the empirical minima clear
it by $1.1$–$2.3\times$.

## 4. The comparison

| Units | Required (a) | Permitted (b) | Gap (permitted / required) |
|---|---|---|---|
| $\Delta_H$ (signed defect) | $\ge 1/2 - o(1)$ (LB-1) | UB-1 cap at forced $k=m/16$: $\sqrt m/8 + m/128$ | $\sqrt m/4 + m/64 \to \infty$ |
| $W_1$ (filling cost) | $\ge (1/2)mH + (1/8)q^2$ (§2.1) | counting cap $k(2m-k-1)T \approx q^4/16$ (§3.2) | $q^2/(8\ln q) \to \infty$ (at $H = q\ln q$) |
| Weighted hole mass (flat $w\equiv H$) | $\ge (q/2)H$ (payback holes) | UB-2: $kLH$, $L \ge 8$ forced | UB-2 vacuous (Obs. 1); fails by 1 fiber (Obs. 2) |

In every unit system, required $<$ permitted, and the gap diverges
with $q$. The claim to test is therefore CONFIRMED — and since
required $<$ permitted, no contradiction follows. Note the direction:
the brief's hoped-for contradiction would need required $>$
permitted; the computation gives the reverse inequality with a
diverging gap. The two bounds live at incompatible scales in the
opposite sense from what a contradiction needs: the permitted side is
too generous, not too tight.

What would reverse the comparison? Exactly one of: (i) UIL, which
would make (b) apply at saturation via Theorem 2 ($\Delta_H = 0$ for
subcritical repairs) — but Theorem 2 is signed-only, so a $W_1$
version would still be needed (OB-2); (ii) a payback-distance lower
bound raising (a) toward $q^3/4$ — still below the $q^4/16$ counting
cap, so it cannot reverse the $W_1$ comparison alone. Both together
still leave the counting cap $q^4/16$ vs far-payback $q^3/4$ (ratio
$q/4$). A genuine reversal needs a structural $W_1$ cap for repairs,
which is not in hand in any form.

## 5. Obstructions (exact, ranked by leverage)

1. **Uniform Insertion-Cost Lemma (OPEN; highest leverage).**
   Every insertion costs $\ge c_0 m$ deletions with $c_0 > 1/16$,
   uniformly in position. Written floor is $0.0253$ — a factor
   $2.47$ short of $1/16$. Would make (b) apply at saturation
   (Theorem 2: subcritical repairs have $\Delta_H = 0$). Evidence:
   $q \le 61$, 720 trials, mean $\approx 0.22m$, no middle discount
   (DEFECT-STABILITY.md §4). Without it, lower-vs-upper is ill-posed
   at saturation (TRANSPORT-FLUX §5.3 item 1).
2. **No $W_1$ cap for repairs (OPEN).** UB-1 and Theorem 2 bound the
   signed defect $\mathrm{Defect}_H$, not $\sum|J|$. The only in-hand
   $W_1$ bound is the counting cap $q^4/16$, which exceeds the required
   cost by $q^2/(8\ln q)$. A $W_1$ version of Theorem 2 (an oscillation
   bound for repairs of a perfect core) does not exist in any form.
   Even UIL + payback-distance together do not reverse the $W_1$
   comparison against the counting cap.
3. **UB-2 charging route (CLOSED — no-go, not open).** The pigeonhole
   (§3.3, Obs. 1–2) shows UB-2 can never exclude a subcritical
   saturating repair, for any charge map: as a hole-mass cap it is
   vacuous, and as a deletion floor it fails by exactly one fiber
   ($L \le 7$ needed, $L \ge 8$ forced). Do not pursue the charging
   route for exclusion; its only remaining use is the finite counting
   step itself (already Lean-checked in the fc fork).
4. **Conversion lemmas (OPEN; inherited).** (C2L) cyclic-to-linear:
   a flux lower bound does not convert into a lower bound on the HZ
   linear defect $D$ (TRANSPORT-FLUX §5.3 item 3). Even a large
   $F(B)$ lower bound does not touch the coefficient without it.
   Bulk-compatibility likewise open. These are inherited, not
   re-derived here.

## 6. Replay

`transport-cost-replay.mjs` (Node stdlib only, ~2 s, exit 0; full
output in `transport-cost-run.log`).

- **(A) 2.53% floor, firsthand.** (A1) Constant
  $(5-2\sqrt6)/4 = 0.0252551286084110$ (integer Newton sqrt of 6,
  30 digits; verified in $(0.02525, 0.02526)$); $c > 1/72$ exactly
  ($89^2 = 7921 > 36^2\cdot 6 = 7776$; ratio $1.8182$). (A2) Quadratic
  algebra in $\mathbb Z[\sqrt6]$: $u = 5-2\sqrt6$ satisfies
  $u^2-10u+1 = 0$ exactly; larger root $(5+2\sqrt6)/4 = 2.4747 >
  1/4$. (A3) Threshold integral $\int_0^\infty (A-4mt)_+ dt =
  A^2/(8m)$ exact in 5 $(A,m)$ pairs (BigInt fractions). (A4) Finite
  integrated inequality exact in all 103 insertions across Singer
  fixtures $q = 2,3,4,5,7$ (perfectness asserted in-script; minimal
  $d$ by exhaustive subset search; linear-interval $\Delta$, exact
  integer arithmetic). Min $d/m$: $0.333, 0.250, 0.200, 0.167, 0.125$;
  mean $d/m$ at $q=7$: $0.2194$ — matching DEFECT-STABILITY.md §4.1
  (min $0.125$, mean $\approx 0.22$ at $q=7$).
- **(B) $W_1$ forced profiles.** (B2) Exhaustive odd $v \le 19$:
  10,262 Sidon sets (same count as the defect-transport replay);
  Abel 82,486 checks; triangle lemma 10,384 checks; $W_1$
  flux$=$matching on 333/333 balanced sets. (B3) Concentrated
  fixtures (§2.2 table); 27 single-swap repairs of Singer $q=7$,
  $W_1$ mean $22.6$, max $56$, changed classes $\le 12 \le 14$,
  max $Z_B = 6$. (B4) Asymptotic $F_{\mathrm{req}}$ table (§2.3).
- **(C) Singer-edit budget.** (C1) UB-1 crossover table + exact
  bracket at $m=101$ (cap $0.4772$ at $k=2$, $0.7752$ at $k=3$).
  (C2) Counting-cap table; changed-class bound verified exactly on
  all 27 single-swap repairs. (C3) Fiber pigeonhole table (exact
  integers); natural charge map fibers at $q=7$ ($k=1$: max $6$,
  mean $4.52$; $k=2$: max $6$, mean $3.83$, 40 valid; $k=3$: max $4$,
  mean $3.38$, 8 valid in 4000 tries); every missing class's core
  pair asserted to contain a deleted mark. (C4) Floor-vs-threshold
  factor $2.4747$.

## 7. Lean certification

**CERTIFIED** — `TransportCost.lean` (same standalone style as
`DefectTransport.lean`, Lean 4.35.0-rc2, `public import Lean` only, no
Mathlib): `lean -DwarningAsError=true TransportCost.lean`, exit 0, no
errors, no warnings, no sorry; `#print axioms` gives standard axioms
only for all seven declarations. Build log:
`TransportCost-build.log`.

- `iabs` — no axioms; `le_iabs` — `[propext, Quot.sound]`.
- `flux_lower_bound` — `[propext, Quot.sound]`.
- `payback_triangle_sum`, `payback_triangle` — `[propext,
  Classical.choice, Quot.sound]`.
- `ub2_vacuous` — no axioms; `one_fiber_gap` — `[propext,
  Quot.sound]`.

Filed: `iabs`/`le_iabs` (explicit integer abs, `x ≤ iabs x`);
`flux_lower_bound` (a flux with steps `≥ -1` drops at most one per
step); `payback_triangle_sum`/`payback_triangle` (the descent-area
bound, §2.1, in recursive-sum form — the closed form `p(p+1)/2` is in
the note + replay, not in Lean); `ub2_vacuous`/`one_fiber_gap` (the
UB-2 vacuity arithmetic, §3.3). (Three repair rounds on the way:
`ℕ`/`ℤ` notations and `|x|` abs are unavailable under `public import
Lean` alone — the file uses `Nat`/`Int` and an explicit `iabs`;
`if_pos`/`if_neg` are deprecated-as-errors under
`-DwarningAsError=true`; `le_trans` is not a core name.)

NOT in Lean (written-first, or certified elsewhere): the asymptotic
wrappers (LB-1, UB-1, the escape, UIL); the finite counting step
`Z ≤ k * L` (already Lean-checked in the fc fork's
`weighted_charge_bound`; the counting step itself is verified
numerically in the replay §C3); the closed-form Gauss sum. The Lean
file certifies the two new finite lemmas, not the full comparison.

## 8. Sources and status

- Transport/flux unification: TRANSPORT-FLUX.md (f875665): $W_1 =
  \sum|J|$, LB-1/LB-0, UB-1/UB-2 stated, verdict "disjoint regimes".
  This note prices that verdict exactly (§§3–4) and adds the payback
  triangle to (a).
- Isolation count CLOSED, bulk capacity BOTTLED:
  DEFECT-TRANSPORT-CONTRADICTION.md (7b9688f): injection supplies
  $(1/4-o(1))q$ bulk partners; tightest bulk cap (seam-pair) fails
  by a factor 2. The present note is the orthogonal attack (filling
  cost, not bulk count); its verdict is independent.
- Pairing/injection: DEFECT-TRANSPORT.md + DefectTransport.lean
  (eb65857, Lean-checked, 4.35.0-rc2, standard axioms only).
- Local defect bound: LOCAL-DEFECT-BOUND.md (10f708e). Escape:
  RENEWAL-GAP-IDENTITY.md §5 (06d13b2). Stability: DEFECT-STABILITY.md
  (c1b65de) — UB-1, UIL, Lemma 3, §4 computation cited in §3.4.
- Single-insertion rigidity: INSERTION-INTEGRATED.md (f2ca19b) +
  INSERTION-RIGIDITY-VERIFICATION.md (7034ec7, item #7) — the 2.53%
  figure was already verified there; §6A is an independent firsthand
  re-derivation with new code, per the brief.
- Weighted charging: `research/CyclicDefectEditStability.lean`,
  formal-conjectures fork, branch `research/cyclic-defect-edit-stability`,
  head a3f9f40 (read firsthand via `gh api`, 2026-12-10):
  `weighted_charge_bound`, `deletion_budget`; incidence bound an
  explicit hypothesis.
- No improved Erdős #30 bound is asserted anywhere in this note.
  No Palomar submission. No flagged content processed (postprint
  PP-0008 clone, 1218 worktree, erdos-1168 clone untouched).
