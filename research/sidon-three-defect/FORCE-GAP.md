# Forcing one bad window: the strip-pair slot bound, and why counting cannot close (a)

## Verdict: BOTTLED

Neither (a) nor (b) closes. What this note does:

1. **Audits every counting route** against saturation and shows each is either
   slack by a power of $N$ or tight-but-satisfiable — including a new
   **triple-conflict slack theorem** (Theorem 2.1) proving the middle's triple
   conflicts can never force a gap.
2. **Proves a new strip-pair slot lemma** (Lemma 3.1) for Singer-core surgery:
   installing the required endpoint atoms forces
   $k \cdot L_w \ge q(2-3\sigma^2)/4 - O(\sqrt q)$ deletions, where $\sigma$ is
   the core's own strip mass in units of $\sqrt q$ and $L_w$ its max
   short-neighbour count. At $\sigma = 0$ this is $k \gtrsim \sqrt q/(2(1+\ln v))$.
   The bound is **conditional**: it bites only for $\sigma < \sqrt{2/3}$, and
   the counting is tight — the surgery survives iff a covering/matching
   problem (Lemma L2 below) has a solution.
3. **Censuses** (exact, replayed): Singer cuts admit **no addable point at all**
   for every $q \ge 11$ tested (up to $q=29$, all cuts); greedy surgery gains
   at most $+2$ net at $q \le 7$ and $+1$ at $q \ge 11$, against
   $+0.943\sqrt q$ needed for saturation; the slot inequality holds on 4,476
   surgery outcomes; the triple-conflict cap is loose by $\sim 6\times$ on all
   35,316 exhaustive small Sidon sets.
4. **Pins the exact missing lemmas** L1–L3. No improved Erdős #30 coefficient
   is claimed, no drop is named (see §5 for exactly what is missing to name
   one). No Palomar. Written proof + exact replay only; nothing here is
   Lean-certified.

## 0. Premises (read firsthand; used, not re-derived)

- [UNIFORM-BULK-INVERSE.md](UNIFORM-BULK-INVERSE.md) (commit `b6074f8`,
  branch `research/sidon-three-defect-stability`): if $A_N \subset [1,N]$,
  $|A_N| = \sqrt N + (2\sqrt2/3+o(1))N^{1/4}$, then with $M \approx \sqrt2\,N^{3/4}$
  every bulk window of length $\le RM$ at distance $\to\infty$ (in units of $M$)
  from both ends has mark count $k\cdot\mathrm{length}/N + o(N^{1/4})$ uniformly,
  no gap of order $N^{3/4}$ survives anywhere, and a bulk gap of normalized
  width $\delta \le 1$ with baseline error $\le \delta/8$ costs at least
  $15\delta^5/2048$ of the normalized smoothing defect $E$.
- [BOUNDARY-RENEWAL-INVERSE.md](BOUNDARY-RENEWAL-INVERSE.md): both ends carry
  $(1/\sqrt2+o(1))N^{1/4}$ points in strips of width $h_N$, with
  $(1/2-o(1))\sqrt N \le h_N = o(N^{3/4})$, and the two clusters' internal
  differences occupy $(1/2+o(1))\sqrt N$ distinct distances in $[1,h_N]$.
- [BULK-CLUSTER-BUDGET.md](BULK-CLUSTER-BUDGET.md): $\sum_i \alpha_i^2 \le 1$ for
  disjoint clusters; the two endpoint clusters saturate it ($1/2+1/2=1$). At
  saturation, apart from $o(\sqrt N)$ holes every distance $\le h/2$
  ($h = o(N^{3/4})$) is cluster-internal or middle-realized, and only
  $o(\sqrt N)$ cluster$\times$bulk pairs occur at distance $\le h/2$.
- [MICROSCOPIC-PACKING.md](MICROSCOPIC-PACKING.md): if the strip widths have
  finite $\sqrt N$-limits $\lambda_L,\lambda_R$, then
  $1/(2\lambda_L)+1/(2\lambda_R)\le 1$, so $\lambda_L+\lambda_R\ge 2$; equality
  forces uniform strip densities.
- [CUT-GEOMETRY.md](CUT-GEOMETRY.md): for a Singer core, novel short distances
  satisfy $S_w \le W_w + kL_w$ ($k$ deletions, $L_w$ max short-neighbour count).
- [SINGER-STRIP.md](SINGER-STRIP.md): a Singer core supplies at most
  $(1+o(1))\sqrt q$ points in the union of the two strips, but saturation needs
  $(\sqrt2+o(1))\sqrt q$; so at least $(\sqrt2-1-o(1))\sqrt q$ new points must
  be placed in the strips.
- [TRANSLATION-HOLE-CONTROL.md](TRANSLATION-HOLE-CONTROL.md): a mere translate
  of a Singer core has $o(q)$ short holes and new marks in both strips — but
  only $O(1)$ of them, not $\Theta(\sqrt q)$.
- Corrected HZ parameters (m=128/L6/R8): $a=1.3225455746939083$,
  $b=0.6721449458657326$, $\gamma=0.942837379248193$, gap above $2\sqrt2/3$ is
  $2.83377\times10^{-5}$. The three-defect identity (README.md):
  $c_N = \sqrt{ab} - [N^{1/4}D + (N^{1/4}/2)V + N^{-1/4}B] + o(1)$.

The target was: force one moving window of length $O(M)$ whose mark count
deviates from uniform by $\gg o(N^{1/4})$ — a gap (or excess) of order
$N^{3/4}$ — from simultaneous near-complete short-distance coverage plus the
endpoint clusters plus Sidonness. That is, exhibit the forced gap (a), or
construct a family meeting all conditions (b), or bottle exactly what fails.

## 1. Why the obvious counting does not force a gap

Write $q = \sqrt N$ (so $N^{1/4} = \sqrt q$), $H$ for a scale with
$\sqrt N \ll H \ll N^{3/4}$, $B$ for the bulk (middle) of a saturating family,
$|B| = \sqrt N - (\sqrt2 - 2\sqrt2/3 + o(1))N^{1/4}$.

**Cluster budget.** Tight and saturated by the two ends. It forces the middle
to nearly fill the short distances, but a nearly uniform middle does exactly
that on average: $\sum_{d\le H} r_B(d) \approx H$ is both the required coverage
count and the uniformity prediction. No contradiction; the budget is a
consistency condition, not an obstruction.

**Packing.** Tight at $\lambda_L=\lambda_R=1$: it forces the strips to have
total width $\ge 2\sqrt N$ (finite-$\lambda$ regime) and uniform density at
equality. But it does not force a bad window: uniform-density strips are
exactly what the renewal profile predicts, and wide strips ($\lambda=\infty$)
escape it entirely.

**Variance at scale $H$.** From the finite variance identity
([CRITICAL-VACANCY-BUDGET.md](CRITICAL-VACANCY-BUDGET.md)),
$\sum_t (X_t-\mu)^2 = nh + h(h-1) - n^2h^2/S - 2W_h$ with
$W_h = \sum_{d<h,\ d\ \mathrm{absent}}(h-d)$: at scale $H$ the identity allows
up to $O(\sqrt N)$ missing distances $\le H/2$, while the budget needs
$o(\sqrt N)$. The variance tool is slack by the very factor that matters; it
cannot close the gap between $O(\sqrt N)$ and $o(\sqrt N)$.

**Consecutive-gap pigeonhole.** Inside one $M$-window with $m_W \approx \sqrt2\,N^{1/4}$
points, the number of consecutive gaps $\le h_N$ is at least
$m_W - M/h_N$, and the slots for bulk short pairs are $h_N - \sqrt N/2$.
Forcing beats slots iff $\sqrt N - N/h_N > h_N - \sqrt N/2$, i.e.
$(3/2)\sqrt N > h_N + N/h_N \ge 2\sqrt N$ — false for every $h_N$. The
pigeonhole never flips; the factor-2 slack ($M$ vs the span needed) is exact.

**Window-pair counting.** Within a bulk window, points spaced $\approx\sqrt N$
apart with pseudorandom fine perturbations give exactly the required number
of short pairs with all differences distinct — the fine structure a Singer
set has. Uniformity at scale $M$ does not control fine structure below $M$,
and no window-counting argument can: the bulk is free to be Singer-like at
fine scales, uniform at scale $M$, and short-covering, all at once, as far as
counting can see.

## 2. Triple conflicts are slack by $\sqrt H$ — they never force a gap

**Theorem 2.1 (triple-conflict slack).** Let $B \subset [1,N]$ be Sidon,
$|B| \approx \sqrt N$, and $H \gg 1$. For $x \in B$ let
$N(x) = \{d \le H : x+d \in B\}$. Then $|N(x)| \le \sqrt{2H}+1$ for every $x$,
and
$$\sum_{x\in B}\binom{|N(x)|}{2} \le \frac{H^{3/2}}{\sqrt2},$$
whereas the Sidon cap on the same sum is $\binom{H}{2} \approx H^2/2$.
The ratio is $\sqrt2/\sqrt H \to 0$: the triple-conflict constraint is slack
by a factor $\sqrt H$ and can never force a bad window.

*Proof.* If $d_1 < d_2$ both lie in $N(x)$, the pair $(x+d_1, x+d_2)$ realizes
$d_2-d_1$, so $|N(x)|$ distinct pairs inside one $H$-window give
$\binom{|N(x)|}{2} \le H$ distinct differences $\le H$. Hence
$|N(x)| \le \sqrt{2H}+1$. For the sum: for fixed $d_1<d_2\le H$ there is at
most one $x$ with $x, x+d_1, x+d_2 \in B$ (the pair realizing $d_2-d_1$ is
unique, and it determines $x$), so
$\sum_x \binom{|N(x)|}{2} \le \binom{H}{2}$. The sharper bound follows from
$\sum_x \binom{|N(x)|}{2} \le \frac{\max_x |N(x)|}{2}\sum_x |N(x)|
\le \frac{\sqrt{2H}}{2}\cdot H = H^{3/2}/\sqrt2$, using
$\sum_x |N(x)| = \#\{\text{pairs at distance}\le H\} \le H$ (at most one pair
per distance). Even full concentration of the short pairs on a single point
($|N(x)| \approx \sqrt{2H}$, the max allowed) saturates only the
$H^{3/2}$ bound, a factor $\sqrt H$ below the cap. ∎

The replay checks this on all 3,380 Sidon sets of size 6 in $[1,25]$ and all
31,936 of size 7 in $[1,36]$: worst
$\sum_x \binom{|N(x)|}{2}/(H^2/2)$ is $0.1633$ ($N=25$, $H=7$) and $0.1728$
($N=36$, $H=9$), worst $\max_x |N(x)| = 3 \le \sqrt{2H}+1$. The "middle's
triple conflicts" route is closed, with proof, not just bottled.

## 3. The strip-pair slot lemma (Singer-core surgery)

The only known route to near-saturation is surgery on a Singer perfect
difference set $D$, $|D| = q+1$, $v = q^2+q+1$, read linearly after a cut.
Let $B \subseteq D$ retain all but $k$ points, $E$ be new marks,
$A = B \cup E$ Sidon. Let $w \ge 1$ be a strip width, $s_L, s_R$ the core's
points in the two strips $[0,w)$, $[v-w,v)$, $s = s_L+s_R = \sigma\sqrt q$,
$t_L, t_R$ the new marks in the strips, $t = t_L+t_R$,
$u_L = s_L+t_L$, $u_R = s_R+t_R$,
$H_w = \#\{d \le w : d \notin \Delta(D)\}$ (holes below $w$),
$L_w = \max_{b\in D}|\{b'\in D : 0<|b-b'|\le w\}|$.

**Lemma 3.1 (strip-pair slot bound).** With notation as above,
$$\binom{t_L}{2}+\binom{t_R}{2} \le H_w + kL_w,$$
and, counting new–core strip pairs as well,
$$\Bigl[\binom{u_L}{2}+\binom{u_R}{2}\Bigr]-\Bigl[\binom{s_L}{2}+\binom{s_R}{2}\Bigr]
\le H_w + kL_w.$$

*Proof.* Two new marks in the same strip differ by $< w$; two new marks, or a
new mark and a retained core mark, in the same strip differ by $\le w$. All
such pairs have distinct differences (Sidonness), none in $\Delta(B)$. A
difference $d \le w$ not in $\Delta(B)$ is either not in $\Delta(D)$ at all
(counted in $H_w$) or in $\Delta(D)\setminus\Delta(B)$: then the unique
$D$-pair realizing $d$ involves a deleted point $b$, and $d = |b-b'|$ for a
core point $b'$ within distance $w$ of $b$ — at most $L_w$ such $d$ per
deleted point. The union bound gives both inequalities. The second counts
exactly the strip pairs involving $\ge 1$ new mark: total strip pairs minus
core–core strip pairs. ∎

This is the [CUT-GEOMETRY.md](CUT-GEOMETRY.md) allowance $S_w \le W_w + kL_w$
restricted to strip pairs, with $H_w = W_w$ (a distance $d\le w$ is a hole
iff its unique short arc wraps the cut). The new content is the application
to saturation, which needs two further exact facts:

- **Holes are straddling pairs:** $H_w \le s_L s_R \le s^2/4 = \sigma^2 q/4$,
  since each hole $d\le w$ corresponds to the unique $D$-pair at cyclic
  distance $d$ wrapping the cut, hence with one endpoint in each strip.
- **Discrepancy (Lemma 3.2):** $L_w \le 2w/q + \sqrt q\,(1+\ln v)$.
  *Proof sketch.* $D$ is a perfect difference set, so all nontrivial Fourier
  coefficients satisfy $|\widehat D(\chi)| = \sqrt q$. For an interval $I$ of
  length $2w+1$, $|D\cap I| - (q+1)|I|/v
  = v^{-1}\sum_{\chi\ne1}\widehat D(\chi)\widehat{1_I}(-\chi)$, and
  $|\widehat{1_I}(\chi)| \le \min(|I|, v/(2\pi\,\mathrm{dist}(\chi,0)))$;
  summing over $\chi$ gives the bound. The replay checks the sharper finite
  form: the max window deviation over all starts and $H \in \{1,\dots,144\}$
  is $\le 1.19\sqrt q$ for every $q \le 29$ tested (ratio $0.87$–$1.19$).

**Corollary 3.3 (conditional deletion floor).** Suppose the surgery saturates:
$u_L+u_R = (\sqrt2+o(1))\sqrt q$ (both endpoint atoms installed). Then
$$\binom{u_L}{2}+\binom{u_R}{2} \ge \frac{q}{2} - O(\sqrt q),\qquad
\binom{s_L}{2}+\binom{s_R}{2} \le \frac{\sigma^2 q}{2},$$
so the new strip pairs number at least $q(1-\sigma^2)/2 - O(\sqrt q)$, while
the slots number at most $\sigma^2 q/4 + kL_w$. Hence
$$k\,L_w \ge \frac{q\,(2-3\sigma^2)}{4} - O(\sqrt q).$$
With Lemma 3.2, for $\sigma < \sqrt{2/3} \approx 0.8165$,
$$k \ge \frac{\sqrt q\,(2-3\sigma^2)}{4(1+\ln v)} - O(1/\ln v)
= \Omega\!\left(\frac{\sqrt q}{\log q}\right),$$
in particular $k \gtrsim \sqrt q/(2(1+\ln v))$ when the core supplies no strip
mass ($\sigma = 0$). Saturation needs net gain $e-k = (2\sqrt2/3+o(1))\sqrt q
\approx 0.943\sqrt q$, so $e \gtrsim 0.943\sqrt q + k$ additions are needed.

**The $\sigma$-window.** The bound is vacuous for $\sigma \ge \sqrt{2/3}$:
if the core itself supplies $\ge 0.8165\sqrt q$ strip points, its wrapping
holes ($H_w \le \sigma^2 q/4$) already cover the new strip pairs. The
[SINGER-STRIP.md](SINGER-STRIP.md) ceiling is only $\sigma \le 1+o(1)$, so
the window $[\sqrt{2/3},\,1]$ is open: whether a cut Singer set can carry
$\sigma \ge \sqrt{2/3}$ in strips of width $o(q^{3/2})$ is exactly Lemma L1
below. The counting is tight in the other direction too: at $\sigma=0$ the
slots are $kL_w \approx k\sqrt q$, the need is $\approx q/2$, and the
deletion floor $k \approx \sqrt q/(2(1+\ln v))$ meets it — so the surgery
survives the slot bound iff the freed stars cover the strip-difference set
with $o(q)$ waste (Lemma L2). No counting inequality can decide L2; it is a
covering/matching question.

## 4. Censuses (exact; run `node research/sidon-three-defect/force-gap-replay.mjs`)

Singer cores are built by the projective-orbit construction of
`translation-hole-control.mjs` (prime $q$), perfection verified on every core.
All counts below are exact integers; the script asserts every inequality it
states and exits nonzero on any violation. Runtime $\approx 4$ s.

**Addability — Singer cuts are maximal for $q \ge 11$.** For every cut $t$,
count positions $x \notin B_t$ with $|x-b| \notin \Delta(B_t)$ for all
$b \in B_t$ (i.e. points addable with zero deletions):

| $q$ | $v$ | cuts with $\ge1$ addable point | max addable | mean addable |
|----|-----|-------------------------------|-------------|--------------|
| 3 | 13 | 3/13 | 6 | 0.77 |
| 5 | 31 | 12/31 | 4 | 0.58 |
| 7 | 57 | 8/57 | 2 | 0.16 |
| 11 | 133 | **0/133** | 0 | 0 |
| 13 | 183 | **0/183** | 0 | 0 |
| 17 | 307 | **0/307** | 0 | 0 |
| 19 | 381 | **0/381** | 0 | 0 |
| 23 | 553 | **0/553** | 0 | 0 |
| 29 | 871 | **0/871** | 0 | 0 |

No point can be added to any cut Singer core at $q \ge 11$ without a deletion.
This is the finite shadow of the global-addability bottleneck: a new point's
$\approx q$ differences must all avoid $\Delta(B)$, a set of density $\approx
1/2$; at $q \ge 11$ not one position in $v$ survives that filter, on any cut.

**Surgery — greedy net gain collapses with $q$.** Delete $k$ points, then
greedy-add (smallest-first plus seeded random restarts) to maximality; net
gain is measured against the core size $q+1$. Saturation needs
$+0.943\sqrt q$:

| $q$ | $k=1$ best / mean / positive frac. | $k=2$ best | $k=3$ best | needed |
|----|--------------------------------------|-----------|-----------|--------|
| 5 | +1 / 0.48 / 0.48 | +2 | +1 | +2.11 |
| 7 | +1 / 0.21 / 0.21 | +1 | +2 | +2.49 |
| 11 | +1 / 0.009 / 0.009 | +1 | +1 | +3.13 |
| 13 | +1 / 0.0004 / 0.0004 | — | — | +3.40 |

($k=1$: all cuts $\times$ all deletions, 12 restarts at $q=11$; $k=2,3$:
sampled deletion sets, 6 restarts.) Greedy is a lower bound on achievable
gain, so this is evidence, not a theorem — but the pattern is stark: the best
greedy net gain is $+2$ at $q\le7$ and $+1$ at $q\ge11$, the positive fraction
falls from $0.48$ to $0.0004$, and the gap to the needed $+0.943\sqrt q$
widens with $q$. The (b) route via Singer surgery is not merely unproven; at
every tested scale it is far from saturation even after deletions.

**Slot inequality.** Lemma 3.1 was checked on 4,476 surgery outcomes
($q \in \{5,7,11\}$, $w \in \{\lceil q/2\rceil, q\}$, $k=1$): zero
violations; worst LHS/RHS ratio $0.333$ — at small $q$ the $H_w$ term alone
covers the strip pairs, as §3 predicts (the $kL_w$ term takes over only as
$q\to\infty$, since $t^2/4 \sim 0.043q$ grows linearly while $H_w$ stays
$O(1)$ for $w \sim q/2$).

**Strip ceiling and discrepancy.** Max strip occupancy over all cuts stays
below the finite variance ceiling
$\min_{2w<H<v^{3/4}} \bigl(H/q + \sqrt{qH/(H-2w+1)}\bigr)$ at every $q \le 29$,
$w \in \{\lceil q/2\rceil, q\}$; observed $\sigma = \text{maxStrip}/\sqrt q$
ranges $0.69$–$1.79$ (finite-scale values, consistent with the asymptotic
$(1+o(1))$ ceiling plus $O(q^{-1/4})$ corrections). Max holes below $w$ are
$2$–$6$; max short-neighbour count $L_w$ is $2$–$4$ at these scales. Max
window deviation is $\le 1.19\sqrt q$ (Lemma 3.2 input).

**Triple conflicts.** §2's identities hold on all exhaustive sets above;
worst ratio $0.17$ against the cap.

## 5. What is missing — the exact lemmas, and why no drop is named

**No drop is named.** A forced gap of normalized width $\delta$ would cost
$\ge 15\delta^5/2048$ of the normalized defect $E$ (UNIFORM-BULK-INVERSE.md),
and the coefficient drop would then be read off the three-defect identity
once $E$ is converted to the HZ-normalized $V$ in the bracket
$[N^{1/4}D + (N^{1/4}/2)V + N^{-1/4}B]$ — that conversion is a fixed finite
computation from the certificate ($a,b,\lambda_r$), not a separate obstacle.
What is missing is the forced gap itself. The drop is therefore not
quantified, and the quantification chain is: forced gap $\Rightarrow$
$E \ge 15\delta^5/2048$ $\Rightarrow$ (kernel conversion) $\Rightarrow$
numerical drop below $2\sqrt2/3$. Step one is the open step.

**L1 — Singer-strip sharpness.** Let $s(q)$ be the max over cuts of the core's
points in the union of two strips of width $w$, $q/2 \le w = o(q^{3/2})$.
Is $\limsup s(q)/\sqrt q \ge \sqrt{2/3}$? Variance/Fourier give only
$\le 1+o(1)$; the census is consistent with both. If the answer is NO, then
Corollary 3.3 forces $k \gtrsim \sqrt q/(2(1+\ln v))$ deletions on every
saturating Singer surgery, uniformly.

**L2 — Surgery covering lemma.** With $k = O(\sqrt q)$ deletions, can the
freed short-difference stars $F_j = \{|b_j-b'| : b'\in D,\ 0<|b_j-b'|\le w\}$
cover a prescribed strip-difference set $S$ ($|S| \approx t^2/4 \approx
0.043q$) with $o(q)$ waste, while the surgery also achieves net gain
$(0.943+o(1))\sqrt q$? If NO, then (a) holds against the Singer route
(the only known construction route): saturation via Singer surgery is
impossible, and the obstruction is a covering failure, not a counting one.
The census (best greedy net $+1$ at $q\ge11$ vs $+3.13$ needed) is evidence
for NO, not a proof — greedy is not exhaustive search.

**L3 — Reference-free forcing (the (B) forcing lemma).** For a general,
non-Singer near-saturating family, prove a positive uniform lower bound on
the HZ defect $D$ (or the bulk residual energy) from the endpoint clusters
plus near-complete short-distance coverage plus Sidonness. Equivalently the
uniform insertion-cost lemma (UIL) or the payback-distance bound from the
flux frame ([TRANSPORT-FLUX.md](TRANSPORT-FLUX.md) §5.3, amplification (B)).
This is what a full (a) needs: L1+L2 close only the Singer route. The
addability census shows the shape of L3's difficulty — a new point's
$\approx q$ long differences must avoid a density-$1/2$ set, and at $q\ge11$
no position survives that filter without deletions — but turning that filter
into a uniform positive defect bound for an arbitrary family (no fixed
reference core) is the open step. A structural theorem about saturating
bulks beyond counting (e.g. that the bulk's fine structure cannot
simultaneously realize the complement of $\Delta(L)\cup\Delta(R)$ and stay
uniform at scale $M$) would also serve as L3.

**What (b) would need.** A construction meeting all four conditions at once
(endpoint profiles, bulk uniformity, short-distance coverage, Sidonness).
L2-YES plus global addability (the long-difference filter) would be the
Singer route; the addability census says the long-difference filter already
blocks $k=0$ additions at $q\ge11$, so (b)-via-Singer needs a joint design
solving the short covering and the long filter simultaneously — no such
design is exhibited here, and none is claimed to exist.

## 6. Implications for the amplification lane

- **(B) remains the live route.** Lemma 3.1 is a new tracking device for (B):
  it quantifies the surgery cost of installing the endpoint atoms and reduces
  the Singer-route question to the covering lemma L2. It does not by itself
  give the positive $D$ lower bound (B) needs.
- **(C) still needs the structured-forbidden-set import** (HZ-AMPLIFICATION.md
  §5): the middle must avoid a structured set of forbidden distances derived
  from the endpoint configuration, not merely find enough unused distances.
  Nothing here supplies that; the counting audit (§1) shows why repackaged
  smoothing identities cannot supply it (renewal saturates them).
- **Do not re-run (A)** (phase-resolved transfer — bottled, renewal feasible
  with penalty exactly the gap) **or the QCQP relaxation** (3a409af).
  Do not pursue the scalar $Q(0)$ comparison (closed, PR #40) or the
  reflection route (falsified, PR #45).
- **Next concrete steps, in leverage order:** (i) settle L1 (strip sharpness)
  — a Fourier/discrepancy question, the most tractable of the three;
  (ii) attack L2 as a finite design problem (exact search for covering
  surgeries at $q=11,13$ with the slot bound as a filter);
  (iii) L3, the reference-free forcing lemma, which is the (B) forcing lemma
  itself.

## Status and replay

- Written proof + exact replay only. The analytic estimates (Lemma 3.1,
  Corollary 3.3, Theorem 2.1, Lemma 3.2 sketch) are written, not
  Lean-certified. The finite claims (addability, surgery nets, slot
  inequality, strip ceiling, discrepancy, triple-conflict identities) are
  exactly checked by `node research/sidon-three-defect/force-gap-replay.mjs`
  (see `force-gap-run.log`; runtime $\approx 4$ s; exits nonzero on any
  violation).
- No improved Erdős #30 bound is asserted; no Palomar submission; no
  historical priority claim. Premise files are cited at commit `b6074f8`
  (branch `research/sidon-three-defect-stability`) and the earlier PRs/commits
  listed in §0.
