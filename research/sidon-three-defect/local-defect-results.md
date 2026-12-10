# Local defect bound + four-mark pairing — replay + measurements

Status: **replay complete, all identities verified as stated**. Written
computation, not Lean-certified. No theorem claimed beyond the written
derivations in `LOCAL-DEFECT-BOUND.md` and `FOUR-MARK-PAIRING.md`; no
improved Erdős #30 bound asserted; no novelty claim.

Files:
- `local-defect-replay.mjs` — the replay (Node stdlib only).
  Run: `node research/sidon-three-defect/local-defect-replay.mjs` (~20 s)
- `local-defect-run.log` — full raw output of the run reported here.

## (a) Correction algebra — exact

$v - (m^2-m+1) = -2q\delta - \delta - \delta^2$ for $v = q^2+q+1$,
$m = q+1+\delta$: exact in **7,964 cases** ($2 \le q \le 200$,
$|\delta| \le 2\sqrt q+1$), with $|v-(m^2-m+1)| \le 2q|\delta| +
\delta^2 + |\delta| = O(q^{3/2})$.

## (b) Correction scaling (float table)

correction$/(qH)$ at $\delta = \mathrm{round}(\gamma_0\sqrt q)$,
$\gamma_0 = 2\sqrt2/3$ — i.e. $\approx 2\gamma_0 \cdot H/q^{3/2}$:

| $q$ | $H/q^{3/2}=0.001$ | $0.01$ | $0.05$ | $0.1$ |
|---|---|---|---|---|
| 100 | 0.00187 | 0.01871 | 0.09356 | 0.18711 |
| $10^4$ | 0.00189 | 0.01889 | 0.09444 | 0.18887 |
| $10^6$ | 0.00189 | 0.01887 | 0.09434 | 0.18869 |

Stable in $q$; $\to 0$ iff $H = o(q^{3/2})$.

## (c) Cluster-vs-mean ratio (float table)

$(\ell_{\mathrm{count}}-\mu)^2/(2q)$, $\ell_{\mathrm{count}} = \sqrt2\sqrt q$,
$\mu = mH/v$:

| $q$ | $0.001$ | $0.01$ | $0.05$ | $0.1$ |
|---|---|---|---|---|
| $10^4$ | 0.9986 | 0.9858 | 0.9299 | 0.8623 |
| $10^6$ | 0.9986 | 0.9859 | 0.9305 | 0.8635 |

Checkpoint: $0.9859$ at $H/q^{3/2} = 0.01$, $q = 10^6$ — reproduces the
coordinator's number exactly.

## (d) Variance identity with correction — exact

$\sum_c (X_c - mH/v)^2 = (m-1)H(1-H/v) + H^2[1-(m^2-m+1)/v] +
2\sum_{d<H}(H-d)(r_B(d)-1)$, $v^2$-scaled to integers: exact in
**286 cases** ($q = 2,3,4,5,7,8$; $\delta = -1,0,1,2$; $H$ ladder),
**162** with $\delta \ne 0$. Without the correction term the identity
fails by exactly the correction term in every $\delta \ne 0$ case.

## (e) Pairing classification — exact

$H = \lfloor v/4 \rfloor$. Singer cores are the $P_B = 0$ control;
concentrated sets are the best $|B| = m$ sets from `CYCLIC-DEFECTS.md`
§8(d).

| fixture | $P_B(H)$ | $S_s$ | $C_s$ | $A_s$ | $A_{\ge H}$ | $A_{\mathrm{macro}}$ | $P_B=Z_B$ |
|---|---|---|---|---|---|---|---|
| Singer $q=2,3,4,5,7$ | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| conc $q=4$ $\{0,1,5,17,20\}$ | 2 | 1 | 0 | 1 | 1 | 1 | 3 |
| conc $q=5$ $\{0,2,7,11,29,30\}$ | 3 | 2 | 0 | 1 | 1 | 1 | 4 |
| conc $q=7$ $\{0,2,7,25,39,52,55,56\}$ | 6 | 2 | 2 | 2 | 0 | 0 | 9 |

$P_B(H) = 2C_s + A_{\ge H} + S_s$ exact in every row; $A_s = C_s +
A_{\ge H}$ exact; involution (partner of partner = self, same four
marks, A $\leftrightarrow$ B/C), injectivity of $\varphi$ and $\psi$,
partner-is-duplicated, realizing-pairing-never-parallel, and the
one-$d$-per-witness shared bound: exact on all fixtures and on **34
random Sidon sets** ($q=3,4,5,7$; $\delta = 0,1,2$).

Both dichotomy horns occur at finite $q$ ($q=4,5$: first horn;
$q=7$: second horn). Caveats: the asymptotic regime barely exists at
these $q$ ($H$ vs $\ell = 4,6,9$); shared classes are a large fraction
at small $q$ ($S_s/P_B(H) = 1/2, 2/3, 1/3$). The table checks the
mechanics, not the asymptotic constants.

Corrected fixture: $[0,1,4,14,16,34,37]$ is sometimes cited as a
perfect difference set mod 57; it is **not** Sidon (differences 33 and
3 repeat). The $q=7$ Singer control used here, $[0,9,16,20,39,49,51,52]$,
was found by randomized greedy search and verified to cover all 28
cyclic classes exactly once.

## (f) Carrying capacity

Strip max short pairs per point ($H = \lfloor v/4 \rfloor$): 2, 2, 3 at
$q=4,5,7$. The bulk-middle interval $[2H, v-2H]$ is empty at this $H$,
so the per-middle-point $o(\sqrt q)$ bound is not tested at finite $q$;
it rests on PR #40 §5(iii) (written).

## (g) Finite local-bound chain — exact integers

Concentrated sets, $v^2$-scaled; $\ell$ = joined-cluster length,
clus = cluster marks:

| fixture | $H$ | $\ell$ | clus | var$/(qH)$ | base$/(qH)$ | excess$/(qH)$ | $P_B(H)/q$ |
|---|---|---|---|---|---|---|---|
| conc $q=4$ | 11 | 4 | 3 | 1.16 | 0.48 | 0.68 | 0.75 |
| conc $q=5$ | 11 | 6 | 4 | 1.45 | 0.65 | 0.80 | 0.80 |
| conc $q=5$ | 13 | 6 | 4 | 1.38 | 0.58 | 0.80 | 0.80 |
| conc $q=5$ | 15 | 6 | 4 | 1.29 | 0.52 | 0.77 | 0.80 |
| conc $q=7$ | 11 | 9 | 5 | 1.79 | 0.81 | 0.99 | 0.86 |
| conc $q=7$ | 13 | 9 | 5 | 1.74 | 0.77 | 0.97 | 0.86 |
| conc $q=7$ | 15 | 9 | 5 | 1.69 | 0.74 | 0.95 | 0.86 |

The chain of inequalities is exact at every row. The asymptotic
constants (variance $2$, baseline $1$, excess $1$) are not yet visible
at $q \le 7$ — the $o(1)$ terms are not small there ($H/v = 0.52$ at
$q=4$, $H=11$; cluster counts $3,4,5$ vs $\sqrt2\sqrt q = 2.83, 3.16,
3.74$) — but $P_B(H)/q \ge 1/2$ already holds at every $H$, and the
finite shortfalls sit exactly where the $o(1)$ terms live.

## Headline verdict

- Correction algebra and scaling: **verified** — the window regime
  $H = o(q^{3/2})$ does double duty (mean and correction both $o(1)$).
- Variance identity with correction: **verified exactly**, including
  $\delta \ne 0$.
- Pairing lemma (classification, involution, injectivity, shared bound):
  **verified exactly** on fixtures + 34 random Sidon sets.
- Dichotomy identity $P_B(H) = 2C_s + A_{\ge H} + S_s$: **verified
  exactly** everywhere; both horns realized at finite $q$.
- Per-middle-point capacity: **not tested at finite $q$** (empty bulk
  interval at this $H$); carried by PR #40 §5(iii), written.
- No Lean builds run; no commits made by the replay; nothing outside
  `research/sidon-three-defect/` touched.
