# Family 2 — Sidon internal bridges (Erdős #30)

Doctrine: pyramid→bridge→clone; **the clone inherits the proof plan, never the
proof status**. A proposed bridge is not a result. Every bridge below lists
source theorem + certification level (Lean / written / computational), target
obligation, bridge lemma with exact quantifiers, crossed vs to-prove,
explanation vs premise, mechanism vs rows, kill condition, cheap test,
leverage 1–10, and verdict (proved / proposed / killed).

## Standing corrections (binding on every bridge)

- **Source chain for 2√2/3 ≈ 0.9428090415:** CHO 0.98183 (Acta Math. Hungar.
  2025) is the last refereed record; Hou–Zhao 0.9435 is arXiv, unrefereed;
  Umaru Palomar 000029 (2√2/3, symmetric framework) is Lean-verified, not
  peer-reviewed. "Floor" below means the symmetric-framework floor, not a
  proved floor for Erdős #30.
- **Lower side:** $C^*\ge 0$ is limsup-only (Singer subsequence); all-$N$
  $F(N)\ge\sqrt N-O(N^{21/80})$ (BHP), liminf coefficient unbounded below.
  No lower-bound squeeze on any $\varepsilon$ below; equally, no bridge may
  borrow a liminf statement.
- **Quadrant, not tradeoff curve:** in profile class $\mathcal P$,
  $\eta_N=d_N+(v_N-\mathrm{budget})+e_N$, $\mathrm{budget}=1-2\sqrt2/3$,
  both summands asymptotically $\ge0$; corner $(0,\mathrm{budget})$,
  corner stability $\eta_N\to0\iff d_N\to0$ and $v_N\to\mathrm{budget}$
  jointly. Level planes $\eta=\mathrm{const}$ trade within the quadrant;
  there is **no max-share condition** and no first-order tradeoff to exploit.
- **JCO update (attack wave Front D):** under $\mathcal P$ with fixed parent,
  JCO $\equiv$ scalar ML$_{\bar K}$ with the **same constant**; strictly-weaker
  is false as pinned. JCO's only advantage is pricing $G-\tau-L_0$. Abstract
  separation without (P1) exists but is unrealizable in $\mathcal P$.
- **Model B update (attack wave Front A):** model B $\Rightarrow$ Sidon bound
  is **proved at written level**; Lean covers scalar/index interface only;
  certificate existence is untouched.

Notation (boxcar pin): $H=\lfloor N^{3/4}\rfloor$, $d_N=N^{1/4}D_N$,
$v_N=(N^{1/4}/2)V_N$, $c_N=(k_N-\sqrt N)/N^{1/4}$, $\eta_N=2\sqrt2/3-c_N$,
$\mathcal P$ = (P0) bounded $c_N$, (P1) both endpoint measures $\to\frac12dU$
at scale $\sqrt2N^{3/4}$, (P2) middle uniformity. $\mathcal P$ nonemptiness is
open; ML/OWN $\delta$ is the single flipping lemma inside $\mathcal P$.

---

## S1. (a) Finite tradeoff identity ↔ ML/OWN/JCO profile input

- **Source + certification:** `SidonFiniteTradeoff.lean` (erdos-30 PR #13,
  commit `5a5d459`): `pairMoment + missingMoment = weightTotal`, Lean exit 0,
  standard axioms, zero sorry; collision term is a quantitative non-Sidon
  certificate with **no Sidon hypothesis**. JCO $\equiv$ ML$_{\bar K}$ same
  constant: proved-written (Front D) + Lean scalar (`JcoScalar.lean`).
- **Target obligation:** ML/OWN: $\exists\delta>0$ such that every
  $(A_N)\in\mathcal P$ has $\liminf d_N\ge\delta$ (boxcar), equivalently
  ML$_{\bar K}$ for the combined-certificate kernel.
- **Bridge lemma (exact):** *For every fixed kernel $\bar K$ arising from a
  model-B parent, there exist finite weights $w^{(N)}_d\ge0$ and a scale
  $s_N=\Theta(N^{1/2})$ such that for every Sidon $A\subseteq[1,N]$ with
  bounded $c_N$,
  $d_N^{(\bar K)}(A)=s_N^{-1}\mathrm{missingMoment}_w(A)+o(1)$ and
  $s_N^{-1}\mathrm{weightTotal}_w\to W_{\bar K}<\infty$; hence
  ML$_{\bar K}(\delta)\iff$ every $(A_N)\in\mathcal P$ has
  $\limsup s_N^{-1}\mathrm{pairMoment}_w(A_N)\le W_{\bar K}-\delta$.*
- **Crossed:** finite identity and collision certificate (Lean); JCO = ML, so
  no correlational discount is available to add. **To-prove:** weight choice
  matching $C_{\bar K}$ (or boxcar $C(d)=\frac1H(1-d/H)$), endpoint/bulk
  decomposition of pairMoment on $\mathcal P$, uniformity of $o(1)$ over
  $\mathcal P$, and then the actual pairMoment upper bound — which *is* ML.
- **Explanation vs premise:** identity is accounting (premise), not
  explanation. It becomes mechanism only if pairMoment is bounded above by a
  joint-ownership relation count; otherwise it re-labels $d_N$.
- **Mechanism vs rows:** mechanism-shaped interface, zero rows crossed toward
  $\delta$ by itself.
- **Kill condition:** weights matching $C_{\bar K}$ force
  $s_N^{-1}\mathrm{pairMoment}\to W_{\bar K}$ on some $\mathcal P$ family
  (first-moment saturation, cf. $\lambda\equiv0$, S8), i.e. the identity's
  two sides saturate simultaneously and no $\delta$ is extractable.
- **Cheap test:** evaluate scaled pairMoment/missingMoment on Singer/Bose–
  Chowla translates, the $D=0$ anti-profile, and Fang samples; check the
  $o(1)$ identification and where pairMoment sits vs $W$.
- **Leverage:** 9. **Verdict: proposed** (identity proved; profile bridge and
  $\delta$ open).

## S2. (b) Classification quadrant/stability ↔ combined-certificate H2 ($\kappa_1$)

- **Source + certification:** Theorem C (quadrant corner
  $(0,\mathrm{budget})$, V-LSC $\liminf v_N\ge\mathrm{budget}$,
  $\lambda(\sigma)\equiv0$, stability): proved-written
  (`leapfrog2/front1-classification/CLASSIFICATION.md`) + Lean scalar
  (`ParetoScalar.lean`, exit 0). Combined bridge lemma H1/H2/H3: design,
  conditional (`front2-combined-certificate/COMBINED-CERTIFICATE.md`).
- **Target obligation:** H2 quantitative dichotomy with explicit
  $\kappa_1>0$, feeding $\varepsilon=\frac12\min\{\kappa_1,\,
  G-\tau-L_0+\delta\}$.
- **Bridge lemma (exact):** *There exist $\kappa_1>0$ and a modulus
  $\omega(\eta)\to0$ such that for every Sidon sequence $(A_N)$ with
  $\limsup c_N>2\sqrt2/3-\kappa_1$, some subsequence lies in $\mathcal P$
  (profile-tight) with (P1)/(P2) errors $\le\omega(\eta_N)$; equivalently
  every non-profile-tight sequence has
  $c_N\le2\sqrt2/3-\kappa_1+o(1)$ via $V$-excess over budget.*
- **Crossed:** inside $\mathcal P$, quadrant + stability with
  family-dependent $o(1)$; V-LSC from (P1) alone by Fatou. **To-prove:**
  quantitative modulus (QINV), exclusion of exotic saturators (single
  interior cluster $\alpha=1$; asymmetric endpoints
  $\alpha_L^2+\alpha_R^2=1$, $\alpha_L\ne1/\sqrt2$) with a rate. Scope audit
  B′ itself has conflicting source status (written-established vs open
  pending hypothesis audit); Theorem C does not depend on it, the
  $\varepsilon$ corollary does.
- **Explanation vs premise:** quadrant/stability is explanation inside
  $\mathcal P$ (why both currencies must vanish jointly); H2 is a premise
  about everything outside $\mathcal P$.
- **Mechanism vs rows:** mechanism (uniform modulus), not case rows.
- **Kill condition:** a sequence $c_N\to2\sqrt2/3$ with no profile-tight
  subsequence — asymmetric endpoints or interior cluster saturating — or
  $v_N\le\mathrm{budget}-\kappa$ infinitely often while $c_N$ stays near
  floor outside $\mathcal P$.
- **Cheap test:** hypothesis-by-hypothesis audit of the boundary-renewal +
  uniform-bulk inverse theorems against "$c_N\to$ floor" alone; attempt an
  asymmetric-endpoint construction and measure $c_N,v_N$.
- **Leverage:** 8. **Verdict: proposed** (qualitative shadow written;
  $\kappa_1$ not extracted).

## S3. (c) Renewal tightness ↔ V-budget exact

- **Source + certification:** $I(a)=\int_0^\infty(\varphi_a-1)^2
  =\frac1{4a}-\frac23+\frac a2$ for $0<a<1$; $I=I(1/\sqrt2)=1/\sqrt2-2/3$;
  proved-written (`inverse-path/renewal-tightness/RENEWAL-TIGHTNESS.md`,
  exponential decay of renewal profile cited as input) + Lean scalar step
  exit 0, standard axioms.
- **Target obligation:** V-LSC budget value in Theorem C clause 2 and the
  claim "V supplies no slack at saturation."
- **Bridge lemma (exact):** *For every $(A_N)\in\mathcal P$,
  $\liminf v_N\ge\sqrt2\,I=1-2\sqrt2/3=\mathrm{budget}$, and along any
  sequence with $c_N\to2\sqrt2/3$ the endpoint V-term tends to exactly
  budget, forcing $N^{1/4}D\to0$ and bulk-$V\to0$ via the three-defect
  identity.*
- **Crossed:** the integral, the $e^a$ cancellation, $\sqrt2I=\mathrm{budget}$
  exactly; Fatou step V-LSC. **To-prove:** nothing for the endpoint budget
  given (P1) + V-tightness input; a general-kernel analogue must be re-pinned
  (boxcar $B\equiv0$ does not transfer).
- **Explanation vs premise:** genuine explanation — the ODE for $I(a)$ shows
  *why* V is exactly tight, removing V permanently as a slack source and
  collapsing saturation onto the D-term.
- **Mechanism vs rows:** mechanism; one identity closes a whole channel.
- **Kill condition:** would require (P1) profile parameter $a\ne1/\sqrt2$ at
  saturation, changing $I(a)$; excluded by the pinned profile, so the bridge
  stands or falls with (P1) pinning, not with the integral.
- **Cheap test:** numeric $I(a)$ vs formula on a grid (already consistent at
  $10^{-7}$ before proof); verify $a$ from endpoint mass $1/\sqrt2$.
- **Leverage:** 7. **Verdict: proved** (written + Lean scalar; profile input
  as stated).

## S4. (d) Asymmetric $e$-profile ↔ endpoint renewal density ($L_0$ vs $G$ shape)

- **Source + certification:** Loss determinism: proved-written (Front D §2)
  under block pin (B) + $\mathcal P$ nonempty. Pricing $L_0$ estimates:
  computational, float (`attack-2147/frontB-pricing/`, 12 candidates).
- **Target obligation:** combined-certificate inequality
  $G-\tau-L_0+\delta_{\mathrm{ML},\bar K}>0$ with $L_0$ the true profile
  charge, not an avoidable-peak discount.
- **Bridge lemma (exact):** *Assume (B) (fixed finite blocks
  $\alpha_qN^{3/4}+o(N^{3/4})$, $e_q$ charged per block) and
  $\mathcal P\ne\emptyset$. Then for every $(A_N)\in\mathcal P$,
  $\mathrm{Loss}_N(A_N,e)\to L^*(e)
  =\frac{2}{\sqrt2}\sum_q e_q\,[U(\beta_{q+1})-U(\beta_q)]$,
  $\beta_q=\alpha_q/\sqrt2$, $U(0):=1$ (atom included); hence
  $L_0(e)=L^*(e)$ and the combined route wins iff some parent sequence has
  $\liminf_j[G_j-\tau_j-L^*(e^{(j)})]>-\delta_{\mathrm{ML},\bar K}$.*
  Price consequence: endpoint mass **cannot avoid the $e$-peak** — a peak
  block of positive profile width carries fixed positive mass
  $([U(\beta_{q+1})-U(\beta_q)]/\sqrt2)N^{1/4}$ by (P1); $L_0$ is a fixed
  charge against $G$, and (K2) decorrelation kill collapses to failure of ML.
- **Crossed:** determinism and $L^*$ formula given (B); Front B float pricing
  (all 12 candidates $\mathrm{req}=\tau+\hat L_0-G>0$; best
  `m64_mix0.25`: $\gamma=0.954474$, $G=0.014288$, $\tau=0.011665$,
  $\hat L_0=0.002667$, $\mathrm{req}=4.33\times10^{-5}$ — near-miss, not a
  certificate). **To-prove:** (B) pinned inside H1 (block width,
  $H_N/N^{3/4}\to h$), identification $\hat L_0=L^*(e)$ under the price.py
  scaling $\kappa=\sqrt{\bar a/(2\bar b)}$, exact rational parent.
- **Explanation vs premise:** explanation of why JCO correlation was illusory
  (premise (P1) already fixes Loss); the remaining $G-\tau-L^*$ pricing is
  the real premise to discharge.
- **Mechanism vs rows:** mechanism (deterministic charge); Front B rows are
  evidence of shape, not proof.
- **Kill condition:** $\sup_{\text{parents}}[G-\tau-L^*(e)]\le
  -\delta_{\mathrm{ML},\bar K}$ (repair-sharp form:
  $L^*(e)\ge G-\tau+\delta^*$ for every parent), or $e$ concentrated where
  $U'$ is small only at the cost of $G$ collapsing.
- **Cheap test:** rationalize `m64_mix0.25`, verify covering exactly, compute
  $L^*(e)$ from the $U$-formula and compare with $\hat L_0$; re-run search
  optimizing $\mathrm{req}$, not $\gamma$ alone.
- **Leverage:** 9. **Verdict: proposed** (determinism proved-written;
  $L_0<G$ shape and exact parent open).

## S5. (e) Fang averaged obstruction ↔ JCO/ML correlation

- **Source + certification:** Fang averaged-constraint laws cap averaged-only
  proofs at coefficient $1/2$; endpoint-location ownership does not
  distinguish Fang samples from Bose–Chowla (all location statistics
  overlap); unique-ownership = collision count $C(A)$, i.e. Sidon itself.
  Exact/computational at endpoints, written-only for three-point law
  (`inverse-path/d-term/fang-stress-test/`).
- **Target obligation (as originally hoped):** a correlational/ownership
  statistic paying $\delta_{\mathrm{dir}}$ beyond scalar ML.
- **Bridge lemma that would be needed (exact):** *There exist a statistic
  $S$ depending only on averaged difference data
  ($\mathbb E R_A(d)$ caps) and/or owner-location labels, and $\delta>0$,
  such that every Sidon $(A_N)\in\mathcal P$ has
  $\liminf[d_N+S(A_N)]\ge\delta$ while $S$ is not already implied by
  $C(A)=0$.* **Refuted for both statistic classes:** Fang laws are
  averaged-feasible at coefficient $1/2$ with location profiles matching
  Sidon samples; and independently Front D shows the JCO correlation term
  $L_0-\mathrm{Loss}_N\to0$ on $\mathcal P$, so there is no correlation left
  for any statistic to harvest at fixed parent.
- **Crossed:** negative result — averaged/location channels carry no signal;
  Fang's missing-difference bound is opposite-direction at short scale
  (D-mass must live at $\sqrt N\ll d\lesssim N^{3/4}$, where Fang is silent).
  **To-prove (rescue only):** a genuinely joint, non-averaged statistic —
  OWN lag relations forcing a repeated difference — which is ML itself, not
  a Fang bridge.
- **Explanation vs premise:** Fang explains why the premise class is
  insufficient; it supplies no premise toward $\delta$.
- **Mechanism vs rows:** mechanism-level guardrail; kills a route class, not
  rows.
- **Kill condition:** already met for averaged-only and location-only $S$.
- **Cheap test:** any future proposed statistic must first separate Fang
  samples from matched Bose–Chowla translates; failure = dead on arrival.
- **Leverage:** 6 as guardrail, 0 as proof route. **Verdict: killed.**

## S6. (f) Model B implication ↔ certificate existence/pricing

- **Source + certification:** model B (two-sided covering (1L),(1R), $b>0$)
  $\Rightarrow F(N)\le\sqrt N+\sqrt{ab}\,N^{1/4}+O(1)$: proved-written
  (Front A), Lean scalar/index interface exit 0, exact-rational finite
  checks computational. Symmetrization failure (S7) is about converting
  certificates, now moot for validity.
- **Target obligation:** existence of exact model-B data with $ab<8/9$
  (equivalently $\gamma<2\sqrt2/3$), or its refutation.
- **Bridge lemma (exact):** *If there exist integers $m,L,R\ge1$,
  $\lambda_r\ge0$, $\sum_r\lambda_r=1$, kernels $p^{(r)}\ge0$,
  $\sum_ip^{(r)}_i=1$ (no symmetry), and $w^{L,(r)},w^{R,(r)}$ satisfying
  $\sum_r\lambda_rC_q(p^{(r)},w^{L,(r)})\ge1$ and
  $\sum_r\lambda_rC_q(\tilde p^{(r)},w^{R,(r)})\ge1$ for all $0\le q\le n$,
  with $ab<8/9$, then $F(N)\le\sqrt N+\gamma N^{1/4}+O(1)$,
  $\gamma=\sqrt{ab}<2\sqrt2/3$ — a uniform $\varepsilon=2\sqrt2/3-\gamma>0$
  with no ML/OWN input.*
- **Crossed:** validity direction (written); search space is the right
  feasible set (model A one-sided is spurious, $\inf\gamma=0$). Front B
  pricing: no candidate has $\gamma$ or QP-$\gamma$ below floor (min
  QP-$\gamma=0.942906>0.942809$), all $\mathrm{req}>0$ — computational
  near-miss only. **To-prove:** existence, or ML-REPAIR (asymmetry never
  beats symmetric optimum at finite parameters) / ML-DUAL ($ab\ge8/9$ for
  all model-B data via one dual vector); exact rational certification of any
  float optimum.
- **Explanation vs premise:** implication is explanation (asymmetric
  certificates now speak about $F(N)$); existence is a bare premise.
- **Mechanism vs rows:** mechanism gate; Front B rows price the combined
  route (S4), they do not cross this bridge.
- **Kill condition:** ML-REPAIR or ML-DUAL proved — then asymmetric-alone
  cannot beat the floor and only the combined $G-\tau-L_0+\delta$ route
  (S4) remains.
- **Cheap test:** exact-rationalize best Front B parents, verify (1L),(1R),
  $ab$; scale $(m,L)$ search with $\mathrm{req}$ objective and report
  $G,\tau,L_0$, not just $\gamma$.
- **Leverage:** 10 if certificate exists (flips outcome outright, bypasses
  ML); evidence so far points the other way. **Verdict: proposed**
  (implication proved-written; existence open).

## S7. Symmetrization counterexample / bilinear covering ↔ H1 deficit charging

- **Source + certification:** covering is bilinear in (kernel, boundary);
  fixed-$\gamma$ feasible set non-convex, exact counterexample
  $p=(0,1)$, averaged covering $3/4<1$ (written, exact;
  `asymmetric-kernel/phase1-symmetrization.md`, erdos-30 PR #14 merged).
  Deficit identity $e_q\le[\sum_r\lambda_rC_q(\delta^{(r)},\omega^{(r)})]_+
  \le\sqrt{\Delta a\Delta b/2}$: exact algebra (combined-certificate §3).
- **Target obligation:** H1 relaxed interface:
  $c_N(A)\le\sqrt{\bar a\bar b}+\mathrm{Loss}_N(A,e)-d_N^{(\bar K)}(A)+o(1)$
  for every Sidon $A\subseteq[1,N]$, $o(1)$ depending on certificate only.
- **Bridge lemma (exact):** *For every feasible model-B parent with
  $\bar b>0$, symmetrized data $(\bar p,\bar w)$ and deficit profile
  $e_q=[1-\sum_r\lambda_rC_q(\bar p^{(r)},\bar w^{(r)})]_+$, H1 holds with
  $\mathrm{Loss}_N$ as in S4 and $d_N^{(\bar K)}$ the $\bar K$-weighted
  missing-difference mass; in particular $e\equiv0$ iff $\delta\equiv0$ or
  $\omega\equiv0$ subcases, where H1 collapses to symmetric Lemma 2.1.*
- **Crossed:** non-convexity mechanism, deficit identity, symmetrization
  subcases. **To-prove:** H1 itself — edit of Hou–Zhao proof charging
  covering deficit per boundary point + three-defect energy slack re-pinned
  for $\bar K$ (boxcar identity does not transfer), index bookkeeping both
  ends, block pin (B).
- **Explanation vs premise:** counterexample explains *where* asymmetry can
  live (joint kernel+boundary only); H1 is the unproved premise converting
  that opening into a bound.
- **Mechanism vs rows:** mechanism (bilinear cross term is the whole game).
- **Kill condition:** H1 fails in sign or scale (Loss charged at wrong order,
  or $-d_N^{(\bar K)}$ credit unavailable), or repair-sharp
  $L^*(e)\ge G-\tau+\delta^*$ for all parents.
- **Cheap test:** verify H1 numerically on exact Sidon instances (Singer,
  Bose–Chowla) for a priced parent: LHS $c_N$ vs RHS terms at several $N$.
- **Leverage:** 8. **Verdict: proposed.**

## S8. Lag frontier $\lambda(\sigma)\equiv0$ ↔ OWN/HIDE localization

- **Source + certification:** $\lambda(\sigma)=0$ for $\sigma\in(0,\sqrt2)$,
  missing-mass measures $m_N$ total $d_N+o(1)$, no escape to lag 0:
  proved-written (Theorem C clause 5; localization from bulk-budget input).
- **Target obligation:** OWN interface — finite lag relations at lags
  $d\asymp H$ forcing $\delta$, or HIDE:
  $\exists\theta\in(0,1),\delta'>0$ with
  $\liminf N^{-1/2}\#\{\text{missing }d:\theta H\le d\le(1-\theta)H\}\ge\delta'$
  on $\mathcal P$ (sufficient for ML, $\delta=\theta\delta'$).
- **Bridge lemma (exact):** *For every $(A_N)\in\mathcal P$,
  $\lim_{\varepsilon\to0}\limsup_N m_N([0,\varepsilon])=0$ and
  $m_N((0,\sqrt2])=d_N+o(1)$; hence ML/OWN $\delta>0$ iff missing mass
  $\Theta(1)$ in $d_N$ units is forced at lags bounded away from 0, and any
  OWN relation set $\mathcal R$ with lags in $[\theta,\sqrt2-\theta]$ paying
  $c\sqrt N$ missing count or forbidden-pattern density yields ML.*
- **Crossed:** first-moment packing route dead ($\lambda\equiv0$ is exactly
  its saturation); hiding near $\sigma=1$ (weight $1-d/H$ small) **not**
  excluded. **To-prove:** HIDE or OWN relations; both are ML-strength.
- **Explanation vs premise:** $\lambda\equiv0$ explains why no first-moment
  argument can pay; HIDE/OWN remain premises.
- **Mechanism vs rows:** mechanism (localizes where the flipping lemma must
  act: joint relations at lag $\asymp H$, not short gaps — consistent with
  Fang silence at that scale, S5).
- **Kill condition:** $\mathcal P$ family with missing mass concentrating at
  $\sigma\to1$ and $d_N\to0$ — that falsifies ML itself; or OWN relations
  shown to be T1–T3 relabelings of the Sidon definition (zero content).
- **Cheap test:** lag-resolved missing-mass histograms for candidate
  near-extremal families; check mass near $\sigma=1$ vs band $[\theta,1-\theta]$.
- **Leverage:** 7. **Verdict: proposed** ($\lambda\equiv0$ proved-written;
  HIDE/OWN open).

## S9. Cyclic-lift exclusion ↔ ML falsifier class / near-cyclic stability

- **Source + certification:** cyclic lifts have $\liminf d_N\ge1/2$,
  $\limsup c_N\le2\sqrt2/3-1/2$ (Theorem C clause 6; input cyclic lemma +
  V-LSC, scalar step Lean).
- **Target obligation:** restrict ML falsifiers: any $(A_N)\in\mathcal P$
  with $d_N\to0$ is genuinely non-cyclic; stability version would widen the
  excluded class.
- **Bridge lemma (exact):** *There exists a modulus $\omega(t)\to0$ such
  that for every $(A_N)\in\mathcal P$ within edit distance $tN^{1/4}$ of a
  cyclic lift (same $N$, symmetric difference $\le tN^{1/4}$),
  $\liminf d_N\ge1/2-\omega(t)$; in particular $d_N\to0$ forces distance
  $\ge t_0N^{1/4}$ from every cyclic lift for some fixed $t_0>0$.*
- **Crossed:** exact cyclic case ($t=0$). **To-prove:** stability modulus;
  definition of distance compatible with (P1) profile.
- **Explanation vs premise:** explanation of one excluded sub-corner;
  stability is a premise that would clone the exclusion to a neighbourhood.
- **Mechanism vs rows:** mechanism if modulus exists; currently one row
  (exact lifts).
- **Kill condition:** near-cyclic family in $\mathcal P$ with $d_N\to0$ at
  edit distance $o(N^{1/4})$ — stability false, falsifier search reopens
  near Singer-type constructions.
- **Cheap test:** perturb Singer lifts by $tN^{1/4}$ swaps, measure $d_N$ vs
  $t$ scaling.
- **Leverage:** 6. **Verdict: proposed** (exact-lift clause proved as input;
  stability open).

## S10. Bulk budget $\sum\alpha_i^2\le1$ ↔ asymmetric-endpoint exclusion (H2 mechanism)

- **Source + certification:** disjoint thin clusters satisfy
  $\sum_i\alpha_i^2\le1$ (finite deletion inequality, boxcar convolution +
  Cauchy–Schwarz, written input); endpoint clusters saturate
  $1/2+1/2=1$ in $\mathcal P$ (Theorem C clause 1, input).
- **Target obligation:** quantitative exclusion of asymmetric endpoints
  $\alpha_L^2+\alpha_R^2=1$, $\alpha_L\ne1/\sqrt2$, as H2's mechanism (S2).
- **Bridge lemma (exact):** *There exists $\kappa(\alpha_L,\alpha_R)>0$,
  continuous with $\kappa=0$ iff $\alpha_L=\alpha_R=1/\sqrt2$, such that
  every Sidon sequence with endpoint cluster masses
  $(\alpha_L+o(1))N^{1/4}$, $(\alpha_R+o(1))N^{1/4}$ in $o(N^{3/4})$ strips
  and $\alpha_L^2+\alpha_R^2\le1$ has
  $\limsup c_N\le2\sqrt2/3-\kappa(\alpha_L,\alpha_R)$, via $V$-excess
  $v_N-\mathrm{budget}\ge\kappa$ computed from $I(a)$ at the two endpoint
  parameters.*
- **Crossed:** budget inequality and saturation at symmetric point; $I(a)$
  formula (S3) prices each endpoint. **To-prove:** $V$-excess as explicit
  function of $(\alpha_L,\alpha_R)$ off the symmetric point, uniformity,
  middle/transition control without assuming (P2).
- **Explanation vs premise:** candidate explanation for *why* H2 holds
  (asymmetry pays V-excess through $I(a)$ curvature); until computed, H2
  remains premise.
- **Mechanism vs rows:** mechanism — this is the concrete route to
  $\kappa_1$ in S2.
- **Kill condition:** asymmetric-endpoint family with $c_N\to2\sqrt2/3$ and
  $v_N\to\mathrm{budget}$ — i.e. $I(a)$ pricing does not penalize asymmetry
  once both ends and bulk are accounted.
- **Cheap test:** compute candidate $\kappa(\alpha_L,\alpha_R)$ from $I(a)$
  analytically/numerically; check minimum at symmetric point and curvature.
- **Leverage:** 8. **Verdict: proposed.**

## S11. Kernel comparability: boxcar ML ↔ ML$_{\bar K}$ (JCO's kernel)

- **Source + certification:** gap flagged in Front D §1: JCO $\equiv$
  ML$_{\bar K}$ is **not** boxcar ML of classification; no implication
  established. Boxcar ML is what Theorem C\* needs; ML$_{\bar K}$ is what
  H3/combined certificate needs.
- **Target obligation:** transfer $\delta$ between kernels so S1/S4/S7 feed
  Theorem C\* and vice versa.
- **Bridge lemma (exact):** *For every fixed parent kernel $\bar K$ there
  exist $0<c_1\le c_2<\infty$ and $N_0$ such that for all $N\ge N_0$, all
  Sidon $A\subseteq[1,N]$ with bounded $c_N$,
  $c_1d_N^{\mathrm{box}}(A)-o(1)\le d_N^{(\bar K)}(A)
  \le c_2d_N^{\mathrm{box}}(A)+o(1)$; hence
  ML$_{\bar K}(\delta)\Rightarrow$ boxcar ML$(\delta/c_2)$ and
  boxcar ML$(\delta)\Rightarrow$ ML$_{\bar K}(c_1\delta)$ on $\mathcal P$.*
- **Crossed:** nothing — this is a pure gap, currently papered over by
  using "$d_N$" for both. **To-prove:** pointwise/asymptotic comparison
  $C_{\bar K}(d)$ vs $C_{\mathrm{box}}(d)$ over lag ranges, especially
  $\sigma\approx1$ where missing mass may hide (S8) and where kernel
  supports ($H_{\bar K}$ vs $H$) may mismatch.
- **Explanation vs premise:** premise, but load-bearing: without it the
  combined certificate and classification pyramids are not actually bridged.
- **Mechanism vs rows:** mechanism (uniform comparability), or its failure
  localizes exactly where a falsifier hides.
- **Kill condition:** ratio $C_{\bar K}(d)/C_{\mathrm{box}}(d)\to0$ on a lag
  band carrying $\Theta(1)$ missing mass for some $\mathcal P$ family —
  then ML$_{\bar K}$ can hold while boxcar ML fails (or conversely), and
  the two $\delta$'s decouple.
- **Cheap test:** plot ratio $C_{\bar K}/C_{\mathrm{box}}$ vs $\sigma=d/H$
  for Front B priced parents; check support and minimum ratio on
  $[\theta,\sqrt2]$.
- **Leverage:** 9. **Verdict: proposed.**

## S12. $\mathcal P$ nonemptiness ↔ ML vacuity / B′ dichotomy

- **Source + certification:** $\mathcal P$ nonemptiness open (classification
  §1); if $\mathcal P=\emptyset$, ML/JCO hold vacuously for every $\delta$
  but $L_0$ as sup over empty set is ill-formed (Front D corollary 5);
  endpoint profiles at both ends are realizable in a real Sidon set
  (low-digit placement, written input), middle fill is the open part.
- **Target obligation:** decide which horn carries the $\varepsilon$:
  emptiness + B′, or nonempty $\mathcal P$ + ML/OWN $\delta$.
- **Bridge lemma (exact):** *Exactly one of: (i) $\mathcal P=\emptyset$ and
  B′ holds (every $c_N\to2\sqrt2/3$ sequence has a $\mathcal P$
  subsequence), in which case no floor-approaching sequence exists and
  $\exists\varepsilon>0$ with $|A|\le\sqrt N+(2\sqrt2/3-\varepsilon)N^{1/4}$
  for all large $N$; or (ii) $\mathcal P\ne\emptyset$, in which case
  $\varepsilon>0$ via this route iff ML/OWN $\delta>0$ (S1) plus B′.
  In case (ii) every ML falsifier additionally fills the middle to nearly
  $\sqrt N$ points without reusing endpoint-spent differences.*
- **Crossed:** dichotomy logic; endpoint realizability. **To-prove:**
  nonemptiness (construction: endpoints + middle fill) or emptiness;
  B′ audit (S2).
- **Explanation vs premise:** explanation of where the difficulty lives
  (middle fill vs corner exclusion); either resolution is a premise for
  $\varepsilon$.
- **Mechanism vs rows:** mechanism — joint cluster budget already forbids a
  third comparable cluster, so construction must be genuinely diffuse in
  the middle.
- **Kill condition:** construction of $(A_N)\in\mathcal P$ with $d_N\to0$
  kills ML and this whole route (but proves nonemptiness); proof of
  $\mathcal P=\emptyset$ without B′ leaves exotic saturators untouched.
- **Cheap test:** attempt explicit middle-fill construction at moderate $N$
  with endpoint clusters imposed; measure achievable $c_N,d_N,v_N$ vs corner.
- **Leverage:** 7. **Verdict: proposed.**

---

## Counts and top leverage

- **Bridges:** 12 total — **1 proved** (S3 renewal↔V-budget), **10 proposed**
  (S1, S2, S4, S6, S7, S8, S9, S10, S11, S12), **1 killed** (S5
  Fang/averaged-location correlation). Sub-parts proved inside proposed
  bridges (finite identity S1, Loss determinism S4, model-B implication S6,
  $\lambda\equiv0$ S8, cyclic clause S9) do **not** upgrade their verdicts:
  clone inherits plan, never status.
- **Top leverage:** S6 certificate existence (10 — bypasses ML entirely if
  $ab<8/9$ data exists; ML-REPAIR/ML-DUAL is its kill), then S1 finite
  tradeoff→ML interface, S4 $e$-profile pricing ($G-\tau-L^*+\delta>0$,
  Front B best req $4.33\times10^{-5}$ float), and S11 kernel comparability
  (9 each — S11 is the cheapest and currently load-bearing gap between the
  classification and combined-certificate pyramids).
- **Single flipping lemma remains ML/OWN $\delta$** (now = ML$_{\bar K}$ via
  JCO≡ML, modulo S11); every proposed bridge either prices it (S4, S6, S7),
  localizes it (S8, S9, S12), scopes it (S2, S10), or interfaces it (S1,
  S11). No $\delta$, $\varepsilon$, or coefficient below $2\sqrt2/3$ is
  claimed anywhere above.
