# Variable-cut attack on the augmented-Singer route — PIN

Status: **definitions pinned, computation pending**. This note pins the
attack exactly. It claims no theorem yet. Sources and status are recorded
per claim, per repo house rules.

## Background (what is already closed)

- Pure-Singer route: CLOSED by the circular variance obstruction
  (`SINGER-STRIP.md`, commit 15e4f5d). For every cut and multiplier, a
  Singer core supplies at most $(1+o(1))v^{1/4}$ points in the two
  endpoint strips combined, while the forced profile needs
  $(\sqrt2+o(1))v^{1/4}$. Any Singer-based completion must add at least
  $(\sqrt2-1-o(1))v^{1/4}$ new points at the ends, even allowing
  deletions.
- The AUGMENTED-Singer route (Singer core + added points) is still open.
  That is the target of this attack.
- Endpoint profiles can coexist in a real Sidon set
  (`ENDPOINT-REALIZABILITY.md`): the obstruction must come from bulk
  size / joint short-difference saturation / finer endpoint control,
  not from the two limiting profiles alone.
- Cluster budget (`BULK-CLUSTER-BUDGET.md`): disjoint thin clusters of
  diameter $o(N^{3/4})$ with sizes $\alpha_i N^{1/4}$ satisfy
  $\sum_i \alpha_i^2 \le 1$. The two endpoint clusters spend the whole
  budget. At saturation the middle must nearly fill the remaining
  short gaps at every intermediate scale.
- Completion framework (`COMPLETION-OVERLAP.md`,
  `ONE-ENDPOINT-FOREST.md`): for a fixed Sidon seed $E$ and a Sidon pool
  $S$, the hyperedges are the supports in $S$ of equalities between two
  distinct unordered pair sums of $E\cup S$. Each mixed collision is a
  hyperedge of size at most three. A completion is exactly an
  independent set of that rank-$\le$3 hypergraph. A pair of middle
  points belongs to at most three mixed conflicts
  (`COMPLETION-OVERLAP.md`, Lean-checked). One deletion can clear
  arbitrarily many conflicts — a star through one point, no pair shared
  (`DELETION-STAR.md`) — so pair-codegree bounds cannot control the
  deletion payoff. The handoff there asks for a *distribution* bound on
  conflict mass at a small deletion set for a dense Singer core.
- Middle-fill numbers (PR #29): singer-native holes 0.03–0.13× a
  Poisson-random baseline at the same size; hole-filling is easy for a
  near-optimal ruler and hard otherwise; every endpoints-first family
  was at 2–7$\sqrt N$ holes. All families passed the translate test.

## Setup (pinned)

Let $v=q^2+q+1$ and $D\subset\mathbb Z/v$ a Singer perfect difference
set, $|D|=q+1$. A *linearization* is $\varphi(x)=(ux+b)\bmod v$ with
$u$ a unit mod $v$, $b\in\mathbb Z/v$; the parameter $t=(u,b)$ is the
**cut**. (SINGER-STRIP's obstruction is uniform over all cuts and
multipliers, so the cut ranges over all linearizations.)

Fix a strip width $w=o(v^{3/4})$ (finite proxy: $w\approx v^{1/2}$;
computation tries both). At cut $t$:

- Core: $E_t=\varphi(D)\subset[0,v-1]$.
- Strips: $L_t=[0,w)$, $R_t=(v-w,v-1]$.
- Candidate middle: $M_t=(L_t\cup R_t)\setminus E_t$ — strip positions
  not already in the core.

### Conflict hypergraph $C(t)$

On vertex set $M_t$, after the size-1 pre-filter:

- **Size-1 (pre-filter):** $m\in M_t$ is dropped if $E_t\cup\{m\}$ is
  not Sidon, i.e. $m$ collides with the core alone
  ($m=e_1+e_2-e_3$ for core $e_i$). Survivors: $M_t^*$.
- **Size-2 edges:** $\{x,y\}\subset M_t^*$ is an edge if
  $E_t\cup\{x,y\}$ is not Sidon (their difference is a core
  difference, or their sum equals a core pair sum).
- **Size-3 edges (the load-bearing triples):** $\{x,y,z\}\subset M_t^*$
  is an edge if $E_t\cup\{x,y,z\}$ is not Sidon while every pair is
  compatible — equivalently, some $e\in E_t$ satisfies
  $e=x+y-z$ or $e=x+z-y$ or $e=y+z-x$ (a middle-middle difference
  equals an endpoint-middle difference). This is the mixed triple of
  `COMPLETION-OVERLAP.md`.

$\tau(C(t))$ = minimum vertex-cover size of $C(t)$ (minimum middle
points to delete to kill all conflicts at cut $t$).
$\alpha(C(t))=|M_t^*|-\tau(C(t))$ = largest completable addition in
the strips at cut $t$.

Core deletions: deleting a core strip point $e$ costs one strip point
and removes the triples it witnesses. The strip-count target below is
stated net of core deletions (SINGER-STRIP already accounts for them:
the core supplies $\le(1+o(1))v^{1/4}$ in the strips even allowing
deletions). **Correction (Dec 10):** the no-deletion $\alpha(C(t))$ is
only the $k=0$ case. A sanity check at $q=2,3$ shows $|M_t^*|$ mean
$0.12$–$0.23$ — almost no candidate survives $E_t\cup\{m\}$ Sidon —
so $\alpha\approx0$ trivially there. That is NOT the obstruction: the
construction may delete core points to unblock candidates. The binding
quantity is the **net strip gain**
$A_t^{\mathrm{net}}=\max_K(|A'(K)|-|K\cap\mathrm{strips}|)$ over core
deletion sets $K$, where $A'(K)$ is the max additions compatible with
$D\setminus K$. Bulk deletions cost total size, not strip count, so
the computation also measures the exchange rate (additions gained per
deletion) and the bulk-free upper bound; the CUT-GEOMETRY allowance
$S_w\le W_w+kL_w$ bounds what $k$ deletions can reclaim.

## Target (exact)

The augmented-Singer construction needs net strip additions at least
$(\sqrt2-1-o(1))v^{1/4}$ (SINGER-STRIP). It can add at most
$A_t^{\mathrm{net}}$ net points in the strips at cut $t$ (necessary
condition: the triple hypergraph counts only mixed-triple avoidance;
other conflict types only make it harder; the net quantity already
accounts for the deletion tradeoff).

**Uniform obstruction:** $\min_t A_t^{\mathrm{net}} \le (\sqrt2-1-\delta)v^{1/4}$
for some explicit $\delta>0$. Equivalently, no cut admits the
required net strip completion. The $k=0$ quantity $\alpha(C(t))$ is a
first measurement, not the obstruction: if $\alpha$ is small only
because the size-1 filter is strict, the deletion tradeoff decides.

**Key distinction (Sven):** a large AVERAGE conflict count does not
exclude an exceptional conflict-free cut. The deliverable is a lower
bound on the MINIMUM over $t$, not on the average. An average-count
argument is not the deliverable.

## Mechanisms (in priority order)

1. **Conflict persistence:** identify triples that survive across long
   intervals of cut positions. Note the mechanism that makes this
   plausible: without wrapping, the equation $e=x+y-z$ is
   translation-invariant in the cut, so a circular relation persists
   over every cut interval where none of its four points wraps.
2. **Conflict migration:** prove that moving the cut to eliminate one
   conflict necessarily introduces another.
3. **Sweep invariants:** the hypergraph changes only at discrete
   critical cut positions (a point entering/leaving a strip, or a
   wraparound of one of $x,y,z,e$). Between consecutive critical
   positions $C(t)$ is constant; exploit an invariant across the sweep.

Ideal form: a lower bound on the minimum through a persistent matching
(a set of pairwise-disjoint triples present at every cut) or an
invariant under cut movement.

## What would falsify the attack

- A cut $t$ with $\alpha(C(t))$ at or above the
  $(\sqrt2-1)v^{1/4}$ threshold (then the augmented route survives at
  that cut, at least against the triple obstruction), or
- $\tau(C(t))$ small at every $t$ via stars (one deletion clearing
  many conflicts — the DELETION-STAR shape), with no persistent
  matching and no sweep invariant.

Either outcome is a result: a proved obstruction, or a precise bottle
of why the triple system cannot obstruct the route (with the numbers).

## Re-scope: the bridge (Dec 10) — PR #33 macroscopic deletion theorem

PR #33 (`Svyable/unsolved-math-lab`, commit `31413c3`, draft,
"Singer endpoint insertion: macroscopic deletion barrier", stacked on
cut-geometry `0db45f4`, base `research/sidon-three-defect-stability`)
is now on the table. Written proof + exact replay; NO Lean
certification yet. Read firsthand by the coordinator Dec 10.

**What it proves:**
1. **Deletion certificate via winding numbers.** For each new mark $y$
   and each core $x$, perfection supplies a unique ordered pair $(a,b)$
   with $b-a\equiv y-x\pmod v$. Winding $j=(a+y-b-x)/v\in\{-1,0,1\}$.
   Zero winding forces an actual integer-distance collision, so $a$ or
   $b$ must be deleted. The map is an involution with at most two
   preimages per value, so each deleted core point resolves at most
   four indexed zero-winding conflicts per new mark. Exact finite
   certificate $4vk \ge v(m-2c)-2S+M+mx$. Equidistribution gives the
   asymptotic bound: **$|D\setminus B|\ge(1/16-o(1))|D|$** — inserting
   a new mark asymptotically close to the cut requires deleting a
   positive fraction of the entire core. Macroscopic deletion cost,
   not local repair.
2. **Native endpoint obstruction via window variance:**
   $\sum_c(X_c-mH/v)^2=(m-1)H(1-H/v)$ implies every cyclic interval of
   the relevant length contains at most $(1+o(1))\sqrt m$ core marks.
   Native core maximum $1.000$ vs required two-strip profile $1.414$
   ($\sqrt2$) in units of $\sqrt m$ — the two linear endpoint strips
   are one contiguous neighborhood on the circle. At least one new
   endpoint mark is necessary, triggering the deletion theorem.
3. **Lanes eliminated:** native Singer cut, alternative Singer
   multiplier, $o(\sqrt m)$ and $O(\sqrt m)$ core deletions — all
   excluded (for the two-strip concentration profile in the
   same-modulus Singer model, not arbitrary Sidon sets). **Open:**
   macroscopic core replacement, non-Singer construction, general
   concentration obstruction.
4. **Verification (exact integer, all passed):** 1,686 perfect
   difference cores; 79,838 outside-mark cases; 6,444,216 deletion
   cases; 3,569,238 valid Sidon completions; 92,886 window variance
   checks. Constant $1/16$ not claimed optimal; no improved Erdős #30
   bound asserted.

**Next target — the bridge (Sven):** bridge macroscopic deletion to
unavoidable short-distance holes — prove
$|D\setminus B|=\Omega(\sqrt N)\implies\exists h:\mathrm{holes}(h)=\Omega(\sqrt N)$
under the precise endpoint and completion hypotheses. That would
eliminate the remaining same-modulus Singer repair lane, including
macroscopic replacements. **The local-edit search is no longer the
priority.** The obstruction now concerns the stability of the entire
difference-covering structure.

**Bridge definitions (pinned):** $N=v$, $m=|D|=q+1\approx\sqrt N$,
$B\subseteq D$ the retained core, $K=D\setminus B$ with
$|K|\ge(1/16-o(1))m$ forced by the deletion theorem when an endpoint
mark is inserted, $A=B\cup E$ the purported Sidon completion with the
two-strip profile. $\mathrm{holes}(h)=\#\{d\le h:d\notin\Delta(A)\}$.
The middle must fill the holes the deletions open; the bridge asserts
it cannot fill them all at some scale $h$.

**Mechanism to test:** each deletion removes $\approx 2h/\sqrt v$
short differences (equidistribution), so $k$ deletions remove
$\approx kh/\sqrt v\approx h/8$ short differences at scale $h$ (with
$k\approx m/16$), all distinct values (Sidon-ness). The middle's
$E$-involved pairs within distance $h$ number $\approx h/8$ as well —
a crude tie. The bridge therefore hinges on *efficiency*: perfect
coverage would require every $E$-involved pair to realize a distinct
removed value with zero waste. The computation measures the actual
coverage (bipartite/greedy) vs the removed count. If residual
$\mathrm{holes}(h)=\Omega(\sqrt N)$ at some $h$, uniformly over cuts
(min over $t$, not average), the bridge holds.

**Re-scoped C(t)/τ framework:** $C(t)$ now tracks the deletion-forced
difference coverage: the winding conflicts at cut $t$ force deletions
(PR #33); the bridge asks whether those deletions destroy multi-scale
difference coverage. The local $\tau/\alpha$ and net-gain measurements
remain supporting data (deletion cost / exchange rate), not the
deliverable.

## The bridge is DEAD (Dec 10) — translations kill it

The deletion→holes implication is FALSE. Exact counterexample:
translations of perfect cyclic difference sets. Let $D$ be perfect
cyclic, $|D|=m$, $v=m(m-1)+1$. For every nonzero translation $t$,
$|D\cap(D+t)|=1$, so $B_t=D+t$ has $|D\setminus B_t|=m-1$ — almost
the entire core replaced — yet retains perfect modular difference
coverage. With $L_t(h)=\#\{1\le d\le h:d\notin(B_t-B_t)\}$, the
average over translations is $(1/v)\sum_t L_t(h)=h(h+1)/(2v)$, so for
any fixed $C$ there is a nonzero $t$ with $|D\setminus B_t|=m-1$ AND
$L_t(\lfloor Cm\rfloor)=O_C(1)$ (and by monotonicity at every smaller
scale). Macroscopic replacement with ~zero short-distance holes.
Deletion cardinality is NOT, by itself, a measure of
difference-covering instability. This does not contradict PR #33 (the
translated core still obeys the native endpoint concentration
obstruction). **Stop attacking the unrestricted deletion-to-holes
implication.** The bridge measurements (removed short-difference
coverage) are dead as a deliverable; the $\tau/\alpha$ and net-gain
tables remain supporting data only.

## New invariant: cyclic difference defects (Dec 10)

For a linear Sidon set $B\subset\mathbb Z/v$ ($v$ odd),
$r_B(d)=1_{d\in B-B}+1_{v-d\in B-B}$ for $1\le d\le(v-1)/2$. Each
class is Missing ($r=0$), Perfect ($r=1$), or Duplicated ($r=2$).
Let $Z_B$ count missing, $P_B$ duplicated. Exact counting identity:

$$Z_B-P_B=(v-1)/2-\binom{|B|}{2}.$$

For cardinality-preserving replacements ($|B|=m$, $v=m(m-1)+1$):
$Z_B=P_B$ — every duplicated class is paid for by a missing class.
(For non-Sidon $B$ the identity becomes an inequality
$Z_B-P_B\ge(v-1)/2-\binom{|B|}{2}$; replay to confirm.)

**Theorem candidate (Sven's derivation — replay first, then commit
as a draft PR, PR #33 pattern):** endpoint concentration forces
macroscopic cyclic defects. Generalized window variance for a linear
Sidon $B$ at the matched modulus $v=m(m-1)+1$:

$$\sum_c(X_c-mH/v)^2=(m-1)H(1-H/v)+2\sum_{d=1}^{H-1}(H-d)(r_B(d)-1).$$

Coordinator's hand-check (Dec 10, verified on $q=2$ and on
$B=\{0,1,3\}\subset\mathbb Z/11$): the stated form is exact IFF
$v=m(m-1)+1$; for general $v$ the native term is
$mH+H(H-1)-m^2H^2/v$, i.e. the stated form is off by
$H^2[1-(m^2-m+1)/v]$. The derivation note must state the identity
with the matched-modulus hypothesis (or give the general form with
the correction). Replay (child) tests both regimes.

With endpoint neighborhood $\ell\ge(\sqrt2-o(1))\sqrt m$ and window
scale $m\ll H\ll m^{3/2}$, the windows containing the neighborhood
contribute $\ge(2-o(1))mH$ to the variance against a native
$(1+o(1))mH$, forcing
$\sum(H-d)(r_B(d)-1)\ge(1/2-o(1))mH$, hence
**$P_B\ge(1/2-o(1))m$** and (for $|B|=m$) **$Z_B\ge(1/2-o(1))m$**.
Endpoint concentration forces at least half a core's worth of
missing cyclic difference classes. Proposed title: "Endpoint
Concentration Forces Macroscopic Cyclic Difference Defects." The
missing-class bound assumes cardinality-preserving replacement and
an endpoint neighborhood of stated length; other cardinalities use
the general defect-balance identity — say so in the PR. No Lean
certification claimed, no improved Erdős #30 bound asserted, no
novelty claim.

## PR #34 — the cut has a mass budget (Dec 10)

`Svyable/unsolved-math-lab` PR #34, commit `c558634`, branch
`research/singer-circular-edit-budget`, base `main`, OPEN (not a
draft), "Singer middle: circular variance and cut-localized edit
budgets". Written proof + exact replay (184,033 cases); NOT
Lean-certified. Read firsthand by the coordinator Dec 10.

1. **Exact circular variance** for perfect $D\subset\mathbb Z/v$,
   $v=q^2+q+1$, $|D|=q+1$: $\sum_t(X_h(t)-(q+1)h/v)^2=qh(1-h/v)$.
   Uniform microscopic concentration: $s=o(q^{3/2})\implies
   m\le(1+o(1))\sqrt q$. Required endpoint mass $1.4142$ vs native
   maximum $1.0000$ (deficit $\sqrt2-1$): any completion attaining
   the boundary profile must introduce at least
   $(\sqrt2-1-o(1))N^{1/4}$ new marks in its endpoint strips alone.
   Uniform over cuts, multipliers, perfect cores.
2. **Joint concentration:** $\sum_i|C_i|^2\le(1+o(1))q$ for any fixed
   number of disjoint microscopic clusters, even spatially close.
   Edit constraints (normalized by $N^{1/4}$, $a$ = asymptotic native
   core population near the cut, $\kappa$ = deleted core points,
   $\iota$ = inserted points): **$\kappa\ge(1/2)\sqrt{1-a^2}$** and
   **$\iota\ge\sqrt2-a$**. At $a=0.50$: $\kappa\ge\sqrt3/4\approx
   0.4330$, $\iota\ge\sqrt2-0.5\approx0.9142$. A repair using
   deletions requires the native core to SATURATE its entire
   microscopic concentration budget at the cut.
3. Replay (exact, all passed): variance 129; individual cluster
   inequalities 115,827; joint cluster inequalities 6,450; cut/edit
   inequalities 61,627. Caveats: matched Singer circumference; no new
   general #30 bound; novelty unverified.

**Next lemma (Sven):** the strict microscopic concentration gap —
$\sup_{|I|\le s_q}|D\cap I|\le(1-\varepsilon)\sqrt q$ for
$s_q=o(q^{3/2})$, some universal $\varepsilon>0$. Proving it would
eliminate the entire sub-deletion repair strategy.

## Frobenius cluster deficit — strict gap LANDED, partially (Dec 10)

Sven, commit `e4b47f8`, `FROBENIUS-CLUSTER-DEFICIT.md` +
`frobenius-cluster-deficit.mjs`. Written proof + exact replay
(380,313 inverse-strip overlap checks, 191,817 exact budget checks,
binary-field trace Singer fixtures $q=2,4,8,16$); NOT Lean-certified.
Read firsthand by the coordinator Dec 10.

**Result (classical Singer sets, FIXED characteristic $p$,
$q=p^e\to\infty$):** Frobenius makes copies of a cluster inside the
same core; the copies barely share marks, so they split the quadratic
budget $\sum|C_i|^2\le(1+o(1))q$ — one cluster can't monopolize it.
- $s\le Cq$: $M_q(s)=O_{p,C}(\sqrt{q\log\log q/\log q})=o(\sqrt q)$.
- $s\le Cq^{1+\alpha}$, fixed $J\ge2$, $J\alpha<1/2$:
  $M_q(s)\le(1/\sqrt J+o(1))\sqrt q$. Every $\alpha<1/4$ admits
  factor $1/\sqrt2$; same factor for $s=o(q^{5/4})$ at fixed $p$.
  Strict gap with $\varepsilon=1-1/\sqrt2\approx0.293$ at widths
  $o(q^{5/4})$. Uniform over cuts and unit multipliers.

**Scope (do not overclaim):** strict gap on a SMALLER scale, not the
full $o(q^{3/2})$ range. Does not cover: the whole $o(q^{3/2})$
range, characteristics $p$ growing with $q$, non-Singer perfect
sets, or #30 for general Sidon sets. Replay tests spans $s\le q$
only; the asymptotic claims are written proofs.

**Use:** the sub-deletion repair strategy is now eliminated at
widths $o(q^{5/4})$ in fixed characteristic — PR #34's escape hatch
($a\to1$, a native cluster saturating the concentration budget) is
closed there: $a\le1/\sqrt2$ forces $\kappa\ge(1/2)\sqrt{1-a^2}
\ge1/(2\sqrt2)\approx0.3536$ and $\iota\ge\sqrt2-a\ge1/\sqrt2
\approx0.7071$ unconditionally at those widths. (PR #33's $m/16$
deletion bound is stronger in absolute points once any endpoint
mark is inserted; the Frobenius gap's bite is closing the $a\to1$
escape hatch, not beating $1/16$.)

**Lanes closed vs surviving:** CLOSED — sub-deletion repair at
widths $o(q^{5/4})$ for classical Singer sets in fixed
characteristic. SURVIVING — (i) full-range windows
($q^{5/4}$ to $o(q^{3/2})$: the gap is open there, so $a\approx1$
is not excluded at those widths; note the inverse theorem's strips
have width $h_N=o(N^{3/4})$ with no established upper bound below
$q^{5/4}=N^{5/8}$, so applying Frobenius to the strips needs a
width bound the inverse theorem does not currently give); (ii)
growing characteristic / non-classical perfect sets (no Frobenius
symmetry, or multiplier sizes don't fit); (iii) non-Singer
constructions; (iv) general Sidon sets.

**Extension obstruction (pinned):** Frobenius cannot pass
$q^{5/4}$. The mechanism needs a multiplier $t$ with $s/q\ll t$
(disjointness: overlap $\le1+\sqrt{2s/t}$) AND $t^{J-1}s\ll H\ll
q^{3/2}$ (copies fit in one variance window). For $J=2$ this needs
$s/q\ll t\ll q^{3/2}/s$, nonempty iff $s\ll q^{5/4}$; for general
$J$, $s\ll q^{1+1/(2J)}\le q^{5/4}$. More copies give a better
factor ($1/\sqrt J$) at a NARROWER range — the tradeoff runs the
wrong way for extension. Extending to $o(q^{3/2})$ needs a different
mechanism: a symmetry whose copies do not dilate the span, a budget
argument that does not need all copies in one window, or a
non-variance mechanism at the largest scales. (Averaging also caps
the gap: max $\ge$ average $=s/q$, so at $s$ approaching $q^{3/2}$
the gap must degrade; the lemma's range $s=o(q^{3/2})$ avoids this,
but any proof must be sensitive to $s/q^{3/2}$.)

## Priorities now (Dec 10, in order)

1. **Inverse saturation (PRIORITY route for closing the repair
   lane):** prove the three-defect saturation hypotheses imply a
   bound contradicting the macroscopic cyclic-defect lower bound
   ($P_B,Z_B\ge(1/2-o(1))m$) directly — this may eliminate the
   localization problem entirely. Remaining bridge: cyclic holes vs
   short integer-distance holes (a missing cyclic class guarantees
   both $d$ and $v-d$ absent, but not that $d$ is in the
   short-distance regime the three-defect model needs).
2. **Strict concentration-gap lemma (supporting target):**
   Frobenius covers widths $o(q^{5/4})$ in fixed characteristic;
   the full $o(q^{3/2})$ range is open (see extension obstruction
   above).
3. **Replay first, then commit:** the cyclic-defect derivation PR
   (replay: counting identity, variance identity with defect term,
   translation average, variance-doubling computation) and the
   Frobenius replay (child running).

## Inverse saturation — exact pin (Dec 10, coordinator)

Three-defect identity (`README.md`): $D=\sum_{d\notin\Delta(A)}C(d)$,
$V=\|u-(P/M)Q\|^2$, $B=P-k$, $M[1+a(k-1)/H]-k^2=2MD+MV+B(2k+B)$,
$c_N=\sqrt{ab}-[N^{1/4}D+(N^{1/4}/2)V+N^{-1/4}B]+o(1)$.
Saturation (a sequence with $c_N\to\sqrt{ab}$) requires
$N^{1/4}D\to0$, $N^{1/4}V\to0$, $N^{-1/4}B\to0$.

HZ baseline parameters (from `Svyable/erdos-30`
`research/hou-zhao-optimize/search/hz_baseline_data.json`,
exact rationals, verified Dec 10):
$a\approx1.2731624$, $b\approx0.6991868$,
$\sqrt{ab}\approx0.9434926$ (the HZ paper's 0.9435).
$1/\sqrt2-b\approx0.00792$ (small positive);
$\sqrt{1+b}\approx1.30353$; $(1/\sqrt2)\sqrt{b/a}\approx0.52401$.
Optimized certificate ($m=128$, $\gamma=0.942837379248193$) has
different $(a,b)$ — TBD from the cert kernels, not yet computed.

**The precise open question:** the saturation-vs-concentration
comparison runs through the HZ endpoint weight system $Q$ (exact
shape needed: $M=\|Q\|^2=N+bH-1$ constrains $\int(Q^2-1)$, not
$Q(0)$; candidates $Q(0)=1+b$ vs $Q(0)=\sqrt{1+b}$ give different
comparisons against the profile's smoothed excess
$(1/\sqrt2)\sqrt{b/a}\approx0.52401$ per end). What is needed:
(i) an HZ-native endpoint-profile statement (the inverse theorem
`BOUNDARY-RENEWAL-INVERSE.md` is in Umaru's boxcar framework, not
HZ's kernel framework — the profile is a statement about the sets,
but the transfer to HZ saturation has not been written);
(ii) the exact $Q$ and the exact smoothed-occupancy comparison
$u$ vs $(P/M)Q$ on the endpoint strips at window scale $H$;
(iii) the optimized $(a,b)$ from cert_m128.
Until (i)–(iii) are pinned, inverse saturation is a sketched route
with a named comparison, not a proof. Do NOT claim a new #30
coefficient from it: a naive $V$-comparison would appear to give one,
which is a sign the comparison constants are not yet under control,
not a result.

## Working hypothesis (SPECULATION — pending computation, not a claim)

Independent sanity check by the coordinator (Dec 10, `/tmp/varcut-sanity2.mjs`,
exact brute force over strip subsets, bulk core fixed):

| q | v | w | bulk-fixed max net | max net / $v^{1/4}$ | bulk-free max net |
|---|---|---|---|---|---|
| 2 | 7 | 2 | 1 | 0.615 | 2 |
| 3 | 13 | 3 | 1 | 0.527 | 4 |
| 3 | 13 | 4 | 1 | 0.527 | 3 |
| 4 | 21 | 4 | 1 | 0.467 | 4 |
| 4 | 21 | 5 | 1 | 0.467 | 4 |

Threshold is $(\sqrt2-1)\approx0.4142$. The bulk-fixed max net is 1 at
every tested $(q,w)$, and max net$/v^{1/4}$ falls toward the threshold as
$q$ grows. **Hypothesis:** the bulk-fixed net strip gain is $O(1)$
(perhaps $\le1$) at every cut, uniformly in $q$ and $w$. If true, the
strips can gain at most $O(1)$ net points without bulk deletions, while
the profile needs $(\sqrt2-1)v^{1/4}\to\infty$ — a decisive obstruction.

The bulk-free column warns that bulk deletions do unblock strip points
(up to 4 at $q=3,4$). The exchange rate decides: if one bulk deletion
buys at most one net strip point, then total net gain stays $O(1)$ and
the construction fails on total size as well (it needs $c\,v^{1/4}$
total net). The computation measures the greedy deletion tradeoff curve
to settle the rate. If the rate exceeds 1 somewhere, the hypothesis
fails in its strong form and the obstruction must be re-scoped to the
strip share with the total budget accounted for.

## Status

- Definitions: pinned (this note). Bridge DEAD (translations);
  cyclic defects + PR #34 mass budget + Frobenius deficit now on
  the table.
- Computation (child `bed1ff24`, running): cyclic-defect replay
  (a)–(d) with matched/unmatched-modulus distinction for the
  variance identity; PR #34 replay firsthand; Frobenius replay +
  gap measurements + extension-obstruction check; inverse-saturation
  separation table; concentration-gap sup ratios. Do not commit
  from the child. Report back as `cyclic-defect-results.md`.
- Theorem: the cyclic-defect derivation is drafted
  (`CYCLIC-DEFECTS.md`, uncommitted) pending the child's replay;
  commit as a draft research PR (PR #33 pattern) once the replay
  passes.
- Lean certification: not started. The finite/combinatorial core is to
  be Lean-certified (exit 0, zero sorry, standard axioms only); the
  asymptotic wrapper may be written-first with the finite core
  certified, with the split stated exactly.
- This is an obstruction of the augmented-Singer route, not a Sidon
  bound and not a solved conjecture. Label it as such everywhere.

## Inverse saturation — CLOSED: direct HZ endpoint-weight comparison (Dec 10, PR #40)

PR #40 (`research/renewal-gap-identity`, commit `4b03aaf`, draft, stacked
on PR #38) closes the direct-comparison route. The HZ boundary weight is
eight distinct vectors w_r, not a scalar determined by b; the endpoint
atom is ρ/2 = 0.5040935580438117 in HZ measure units (σ = 1.4027292551219064,
ρ = 1.0081871160876235, γ = 0.942837379248193, γ − 2√2/3 =
0.000028337666130). Under the hypothetical Umaru-saturating profile, the
two HZ endpoint penalties σE + 2σC account for the ENTIRE available gap
exactly (PR #40 equation (2): E + 2C = b − 2ρ/3, hence σ(E+2C) =
√(ab) − 2√2/3). There is no positive margin for a new bound from the
direct HZ comparison. The scalar Q(0) route (1+b vs √(1+b)) is closed
with it. Replay: firsthand in RENEWAL-REALIZABILITY.md §0
(`pr40-replay-verify.py`, `pr40-replay-verify.log`) — exact (a, b),
Decimal cancellation to 1.45e-60, R(d) = d/2 to ≤7.2e-10, kernel identity
(1) for uniform K to +8.3e-17 and for all 8 cert kernels to ≤8e-16,
trim `{'trim': 68265, 'seam': 51379}`.

**Established (PR #38, e100e95):** exact saturation of the fixed HZ
certificate is impossible — limsup c_N ≤ γ − 8.5255e-13 (first-cell
residual; forced mass c ≈ 0.7126066 vs 1/√2; 2c² ≈ 1.015616 vs budget 1) —
but the loss is ~7 orders below the gap. **Killed (PR #38 head 3a409af):**
the finite multi-cell QCQP relaxation — rational witness with
Φ ≈ 1.464e-5, Ψ ≈ 0.663e-5, sum ≈ 2.126e-5 < γ − c₀ ≈ 2.834e-5.
**Top attack is now AMPLIFICATION** (barrier note §3): (A) phase-resolved
transfer, (B) shared missing-difference measure, (C) bulk compatibility.
Burner (e) leads the formulation. Realizability support (pinned inputs
only, no new relaxation): overlap |L∩R′| ≤ 1, sum-distinctness
|L+R′| = |L|·|R|, sumset containment Σ ∩ [0,h] ⊂ Δ(B) up to o(m), and
the saturation lemmas (variance, Fourier flatness, middle variance) —
see RENEWAL-REALIZABILITY.md §§3–4, §7. The reflected set S = L ∪ R′ is
NOT Sidon in general (501/2342 finite violations), so the reflection
route to a strip-width bound is dead.
