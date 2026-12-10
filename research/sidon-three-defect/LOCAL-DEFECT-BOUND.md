# Local defect bound: endpoint concentration forces doubled cyclic distances below H

DRAFT — written derivation, exact replay complete (see §6; replay re-run
firsthand, output in `local-defect-run.log`). Follows the PR #33/#38
pattern: written derivation + exact replay, NO Lean certification claimed,
no improved Erdős #30 bound asserted, no novelty claim. Source: Sven's
brief, Dec 10, 2026 (burner (f), part 1). Status per repo house rules:
proof sketch, not a formal proof.

## 0. What this is

PR #38 (`CYCLIC-DEFECTS.md` §5) proves endpoint concentration forces
$P_B \ge (1/2-o(1))m$ duplicated cyclic classes *globally*, at the matched
modulus. This note localizes that bound: the doubled classes lie **below**
the window scale $H$ — a specific set of short distances to track, not a
global defect count. It does this at the *unmatched* modulus
($|B| = q+1+\delta$, $\delta = O(\sqrt q)$), so it applies both to the
trimmed replacement $B$ ($\delta = 0$, matched) and to the untrimmed
saturating set $A$ ($\delta \approx \gamma_0\sqrt q$) of PR #40 §5. The
price is the unmatched-modulus correction term in the window variance,
which the window regime $H = o(q^{3/2})$ makes negligible — the regime
does double duty (§4).

Together with PR #40 §5 (missing classes escape *outside* every
microscopic scale), this splits the defect: **doubled classes localized
below $H$ (short), missing classes outside every microscopic scale
(long).** The defect splits; §5 says where each half goes.

The bound uses the **Umaru (boxcar) profile** of
`BOUNDARY-RENEWAL-INVERSE.md` — the actual bound being attacked. No HZ
profile transfer is used or needed here.

## 1. Setup and hypotheses (exact)

Fix $q \ge 2$ and $v = q^2+q+1$. Let $B \subset [0, v-1]$ be a linear
Sidon set (all positive integer differences distinct) with

$$|B| = m = q+1+\delta, \qquad |\delta| \le C\sqrt q$$

for some fixed $C$ (in the saturation application $C = \gamma_0 + o(1)$
with $\gamma_0 = 2\sqrt2/3$; for the trimmed replacement of PR #40 §5,
$\delta = 0$). Use the defect notation of `CYCLIC-DEFECTS.md` §1:
for $1 \le d \le (v-1)/2$, $r_B(d) = 1_{d \in B-B} + 1_{v-d \in B-B}$
with $B-B$ the set of **positive integer differences** (load-bearing:
with modular differences the counting identity fails), and
$P_B(H) = \#\{d < H : r_B(d) = 2\}$.

**Cluster hypothesis.** $B$ has a joined endpoint cluster: a cyclic
interval $J$ of length $\ell$ with

$$|B \cap J| \ge (\sqrt2 - o(1))\sqrt q.$$

This is the two end strips of the boundary-renewal inverse theorem glued
across the cut (each end $(1/\sqrt2+o(1))\sqrt q$ marks in a strip of
width $h_N = o(N^{3/4}) = o(q^{3/2})$, so $\ell = o(q^{3/2})$).

**Window regime.** $H$ satisfies $\ell = o(H)$ and $H = o(q^{3/2})$
(possible since $\ell = o(q^{3/2})$). Also $H \le (v+1)/2$, so the
generalized window variance of `CYCLIC-DEFECTS.md` §3 applies.

## 2. Theorem (local defect bound)

Under the hypotheses of §1,

$$P_B(H) \ge (1/2 - o(1))q.$$

In particular the doubled cyclic classes are not spread over all scales:
applying the theorem at any $H' \gg \ell$ with $H' = o(q^{3/2})$ gives
$P_B(H') \ge (1/2-o(1))q$, so the $(1/2-o(1))q$ doubled classes live at
the **cluster scale** $d \lesssim \ell \cdot \omega(1)$, not merely below
$o(q^{3/2})$.

## 3. Proof

**Variance identity (general form).** By `CYCLIC-DEFECTS.md` §3, with
$X_c = |B \cap [c, c+H-1]|$ cyclically and $\mu = mH/v$,

$$\sum_c (X_c - \mu)^2
  = (m-1)H(1-H/v) + H^2\!\left[1-\frac{m^2-m+1}{v}\right]
  + 2\sum_{d=1}^{H-1}(H-d)(r_B(d)-1). \tag{*}$$

The middle term is the unmatched-modulus correction; it vanishes at the
matched modulus $v = m(m-1)+1$, i.e. at $\delta = 0$.

**Variance lower bound.** The $H-\ell+1 = (1-o(1))H$ windows containing
$J$ each satisfy $X_c \ge (\sqrt2-o(1))\sqrt q$, while
$\mu = mH/v = (H/q)(1+o(1)) = o(\sqrt q)$ since $H = o(q^{3/2})$. Hence

$$\left((\sqrt2-o(1))\sqrt q - \mu\right)^2 = (2-o(1))q,$$

so their contribution alone gives

$$\sum_c (X_c-\mu)^2 \ge (2-o(1))qH. \tag{1}$$

(The ratio $(\ell_{\text{count}}-\mu)^2/(2q) \to 1$ as $H/q^{3/2} \to 0$;
replay §6(a): $0.9859$ at $H/q^{3/2} = 0.01$, verified firsthand.)

**Baseline with correction.** The native term is
$(m-1)H(1-H/v) = (1+o(1))qH$, since $m-1 = q+\delta = q(1+o(1))$ and
$H/v = o(1)$. The correction is exactly (§4)

$$H^2\left[1-\frac{m^2-m+1}{v}\right]
  = H^2 \cdot \frac{v-(m^2-m+1)}{v}, \qquad
  v-(m^2-m+1) = -2q\delta - \delta - \delta^2 = O(q^{3/2}),$$

so $|\text{correction}| = H^2 \cdot O(1/\sqrt q) = o(qH)$ iff
$H = o(q^{3/2})$ — the same regime that makes $\mu = o(\sqrt q)$. Hence
the baseline in $(*)$ is

$$(m-1)H(1-H/v) + H^2\left[1-\frac{m^2-m+1}{v}\right] = (1+o(1))qH. \tag{2}$$

**Excess and localization.** From (1), (2), and $(*)$,

$$2\sum_{d<H}(H-d)(r_B(d)-1) \ge (1-o(1))qH,
\qquad\text{i.e.}\qquad
\sum_{d<H}(H-d)(r_B(d)-1) \ge (1/2-o(1))qH. \tag{3}$$

Since $r_B(d)-1 \le 1$, with equality only for duplicated classes (and
$-1$ for missing classes, $0$ for perfect ones), the left side of (3) is
at most $\sum_{d<H,\, r_B(d)=2}(H-d) \le H \cdot P_B(H)$. Thus
$P_B(H) \ge (1/2-o(1))q$. ∎

## 4. The correction, verified exactly

For $v = q^2+q+1$ and $m = q+1+\delta$:

$$m^2-m+1 = q^2+q+1 + 2q\delta + \delta + \delta^2,$$

so $v - (m^2-m+1) = -2q\delta - \delta - \delta^2$ exactly (replay: exact
in 7,964 cases, $2 \le q \le 200$, $|\delta| \le 2\sqrt q+1$). With
$\delta = O(\sqrt q)$ this is $O(q^{3/2})$, and

$$\frac{|\text{correction}|}{qH}
  = \frac{H}{q} \cdot \frac{|v-(m^2-m+1)|}{v}
  = (2\gamma_0 + o(1))\,\frac{H}{q^{3/2}}
  \quad\text{at } \delta = \gamma_0\sqrt q,$$

so correction$/qH \to 0$ iff $H = o(q^{3/2})$ (replay table:
$0.0189$ at $H/q^{3/2} = 0.01$, $0.189$ at $0.1$, stable in $q$).
The window regime does double duty: $H = o(q^{3/2})$ simultaneously
makes the mean negligible ($\mu = o(\sqrt q)$) and the correction
negligible ($o(qH)$). At $\delta = 0$ (trimmed $B$) the correction is
identically zero and $(*)$ is the matched-modulus form of PR #38.

## 5. What this does and does not do

- It gives a **specific set of short distances to track**: at least
  $(1/2-o(1))q$ duplicated classes below $H$ (in fact below cluster
  scale, §2). That set is the input to the four-mark pairing lemma
  (`FOUR-MARK-PAIRING.md`), which tracks where the defect goes next.
- It complements PR #40 §5: doubled classes below $H$, missing classes
  outside every microscopic scale. The defect splits.
- It is NOT a contradiction: it does not by itself rule out saturation.
  It says where the doubled defect is, not that it cannot be there.
- It does NOT give an improved Erdős #30 coefficient. No such bound is
  asserted here.
- It does NOT use the HZ profile. The Umaru profile is the input; the
  HZ transfer of PR #40 §§1–4 is a separate computation.

## 6. Replay

`local-defect-replay.mjs` (computation, run Dec 10; re-run firsthand
before commit — exit 0). Full output in `local-defect-run.log`.

- (a) Correction algebra $v-(m^2-m+1) = -2q\delta-\delta-\delta^2$:
  exact in **7,964 cases**.
- (b) Correction scaling: correction$/(qH) = 0.00189, 0.01887, 0.09434,
  $0.18869$ at $H/q^{3/2} = 0.001, 0.01, 0.05, 0.1$ ($q = 10^6$,
  $\delta = 943$), i.e. $\approx 2\gamma_0 \cdot H/q^{3/2} \to 0$.
- (c) $(\ell_{\text{count}}-\mu)^2/(2q)$: $0.9986, 0.9859, 0.9305,
  $0.8635$ at $H/q^{3/2} = 0.001, 0.01, 0.05, 0.1$ ($q = 10^6$) —
  the coordinator's checkpoint $0.9859$ at $0.01$ reproduced exactly.
- (d) Generalized variance identity $(*)$ with correction: exact in
  **286 cases** ($q = 2,3,4,5,7,8$; $\delta = -1,0,1,2$; $H$ ladder),
  **162** with $\delta \ne 0$; without the correction the identity fails
  by exactly the correction term.
- (g) Finite local-bound chain on the endpoint-concentrated sets of
  `CYCLIC-DEFECTS.md` §8(d) ($q=4$: $\{0,1,5,17,20\}$; $q=5$:
  $\{0,2,7,11,29,30\}$; $q=7$: $\{0,2,7,25,39,52,55,56\}$), exact
  $v^2$-scaled integers: variance$/(qH) = 1.16$–$1.79$, baseline$/(qH)
  = 0.48$–$0.81$, excess$/(qH) = 0.68$–$0.99$, $P_B(H)/q = 0.75$–$0.86$
  (above the $(1/2)q$ bar at every $H$). The asymptotic constants
  ($2$, $1$, $1$) are not yet visible at $q \le 7$ — the $o(1)$ terms
  are not small there ($H/v = 0.52$ at $q=4$, $H=11$; cluster counts
  $3,4,5$ vs $(\sqrt2)\sqrt q = 2.83, 3.16, 3.74$) — but the chain of
  inequalities is exact, and the finite shortfalls sit exactly where
  the $o(1)$ terms live. No finite-$q$ evidence against the asymptotic
  statement; no finite-$q$ proof of it either.

Reproduction: `node research/sidon-three-defect/local-defect-replay.mjs`
(~20 s; the variance checks dominate).
