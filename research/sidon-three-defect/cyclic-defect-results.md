# Cyclic-defect identities, inverse saturation, Frobenius gap — replay + measurements

Status: **replay complete, all identities verified as stated (with the corrections
noted below); measurements recorded**. Written computation, not Lean-certified.
No theorem claimed. All arithmetic exact integers (Node `Number`, values far
below 2^53; extension-obstruction table exact `BigInt`).

Files:
- `cyclic-defect-replay.mjs` — the replay + measurements (Node stdlib only).
  Run: `node research/sidon-three-defect/cyclic-defect-replay.mjs`
- `cyclic-defect-run.log` — full raw output of the run reported here.
- `pr34-replay-extracted.py` — PR #34's embedded replay, extracted verbatim
  from `SINGER-CIRCULAR-EDIT-BUDGET.md` §5 at `c558634` (run with python3).

## Scope corrections (read first)

1. **Bridge STOPPED.** The deletion→holes bridge is dead by the translation
   counterexample (recorded in the redirect); no bridge measurements were run.
   The variable-cut τ/α net-gain table was never computed either — work was
   redirected before any computation began there. There is no supporting
   net-gain table to report.
2. **PR #34 branch correction (verified firsthand).** The branch is
   `research/singer-circular-edit-budget` (not `research/cut-mass-budget`),
   commit `c558634cb6c96b597a6789c4ae102a1c8a195ce7`, PR OPEN, **not** a draft
   (`draft:false`), base `main`. Single-file PR:
   `research/sidon-three-defect/SINGER-CIRCULAR-EDIT-BUDGET.md` (144 lines);
   the replay is embedded in §5, not a separate file.
3. **`r_B(d)` is integer differences, not modular.** `B−B` in the defect
   definitions means the set of *positive integer* differences
   `{b−a : b>a in B}`. With modular differences `r(d)` would be 0 or 2 always
   (B−B symmetric), "Perfect (r=1)" would never occur, and identity (a)
   fails — verified firsthand: for D={0,1,3}, v=7, modular reading gives
   Z−P=−3 vs RHS 0. With the integer-difference reading all identities below
   hold exactly. The derivation note must state this reading.

## PR #34 replay — VERIFIED, counts exact

Extracted §5 and ran it. Output matches the note exactly:

```
{'variance': 129, 'single cluster': 115827, 'joint cluster': 6450, 'cut/edit': 61627}
```

Total 184,033 assertion cases (129 + 115,827 + 6,450 + 61,627). Pass, all
categories. Identities recorded for use: exact circular variance
Σ_t(X_h(t)−(q+1)h/v)² = qh(1−h/v); microscopic concentration bound (2);
joint cluster bound Σ|C_i|² ≤ (1+o(1))q; edit constraints
κ ≥ (1/2)√(1−a²), ι ≥ √2−a.

## Frobenius replay (commit e4b47f8) — VERIFIED, counts exact

Ran `research/sidon-three-defect/frobenius-cluster-deficit.mjs` from commit
`e4b47f86afdc5399c3ce2fd94c946b7c6d2362bc` firsthand:

```
{ overlap: 380313, packing: 191817, controls: 20727 }
```

Matches the note exactly (380,313 inverse-strip overlap checks; 191,817 exact
budget checks). Note: the replay tests spans s ≤ q only; the asymptotic claims
(factor 1/√2 at s=o(q^{5/4}), o(√q) at s≤Cq) are written proofs, replayed
only at small s.

## (a) Counting identity Z_B − P_B = (v−1)/2 − C(|B|,2)

- **Sidon B: exact in 402/402 cases** (Singer cores q=2..13, affine images,
  random Sidon subsets at matched and unmatched moduli, endpoint-concentrated
  sets from §(d)).
- **Non-Sidon B: inequality Z_B − P_B ≥ (v−1)/2 − C(|B|,2) in 94/94 cases,
  strict in all 94** (equality 0/94). So the identity is exact on Sidon sets
  and a strict inequality on every non-Sidon set sampled; equality for
  non-Sidon would require every class's pair count to equal r(d), which the
  random sample never produced.

## (b) Generalized window variance — matched/unmatched split CONFIRMED

Stated form Σ_c(X_c − mH/v)² = (m−1)H(1−H/v) + 2Σ_{d=1}^{H−1}(H−d)(r_B(d)−1).

- **Matched modulus (v = m(m−1)+1): exact in 112/112 cases** (Singer cores
  q=2..13, random Sidon sets of size m at the matched modulus, H ladder
  2..⌊m^{3/2}/2⌋).
- **Unmatched modulus: the stated form FAILS, by exactly the coordinator's
  correction.** Actual − stated = H²[1 − (m²−m+1)/v], verified exactly in
  **704/704 cases** (random Sidon sets at v+2, v+6, 2v+1; also Sidon sets of
  size ≠ m at the matched modulus). So the derivation note must state the
  identity with the matched-modulus hypothesis (or give the general form with
  the correction term). The setting of the theorem *is* the matched modulus
  (cardinality-preserving replacement of a perfect core), so the hypothesis
  is natural there.
- Two replay bugs caught and fixed during this work (both in the replay, not
  the identities): the greedy Sidon generator accepted a point whose two new
  differences collided with each other (a+a′=2x); the correction term was
  missing a factor v in v² units.

## (c) Translation average (1/v)Σ_t L_t(h) = h(h+1)/(2v)

**Exact in 35/35 cases** (q=2,3,4,5,7,8; h ladder incl. ⌊Cm⌋, C=1,2,3).
L_t(h) = #{1≤d≤h : d ∉ integer differences of D+t}. Min over t≠0:

| q | C=1: min_{t≠0} L_t(m) (avg) | C=2: min (avg) | C=3: min (avg) |
|---|---|---|---|
| 2 | 0 (0.86) | 3 (3.00) | 6 (6.43) |
| 3 | 0 (0.77) | 2 (2.77) | 6 (6.00) |
| 4 | 0 (0.71) | 1 (2.62) | 5 (5.71) |
| 5 | 0 (0.68) | 1 (2.52) | 4 (5.52) |
| 7 | 0 (0.63) | 0 (2.39) | 2 (5.26) |
| 8 | 0 (0.62) | 0 (2.34) | 2 (5.18) |

Min ≤ average always; min_{t≠0} = 0 for C=1 at all q and for C=2 at q≥7.
The O_C(1) claim (some nonzero t has L_t(⌊Cm⌋) = O_C(1)) is consistent with
the data; the small-q values exceed C²/2 only at q=2,3, where v is tiny.

## (d)/(3a) Inverse saturation — separation CONFIRMED at q≥4

Endpoint-concentrated Sidon sets by randomized greedy search (strip width
w=⌊v^{3/4}/4⌋, target combined (√2)√m points in the two strips). Core defect
term is exactly 0 everywhere (r=1 for all d). Defect ratio = defect/(|B|·H).

Unconstrained best (size free):

| q | w | \|A\| | strips L/R/tot | tot/√m (target √2≈1.414) | P/m | Z/m |
|---|---|---|---|---|---|---|
| 2 | 1 | 4 | 1/1/2 | 1.155 | 0.750 | 0.000 |
| 3 | 1 | 5 | 1/1/2 | 1.000 | 0.800 | 0.000 |
| 4 | 2 | 6 | 1/2/3 | 1.342 | 0.833 | 0.000 |
| 5 | 3 | 7 | 2/2/4 | 1.633 | 0.857 | 0.000 |
| 7 | 5 | 8 | 2/3/5 | 1.768 | 0.875 | 0.875 |

(Z=0 for q≤5 because |A|=m+1 forces Z−P=(v−1)/2−C(m+1,2)<0; see addendum.)

Defect ratios, concentrated vs core (=0):

| q | H ladder | defect/(mH) | Var/v² core → conc. |
|---|---|---|---|
| 4 | 7, 9, 10 | 0.810, 1.000, 1.067 | 18.67→34.00, 20.57→41.14, 20.95→42.57 |
| 5 | 9, 11, 13 | 0.635, 0.727, 0.813 | 31.94→46.97, 35.48→51.74, 37.74→53.87 |
| 7 | 11, 13, 15 | 0.545, 0.519, 0.500 | 62.14→110.14, 70.25→124.25, 77.37→137.37 |

(q=2,3 have no H in (m, m^{3/2}/2] — the scale window is empty at v=7,13.)

**Constrained addendum (|A|=m exactly — the clean test of the Z_B claim):**

| q | \|A\| | strips tot | P/m | Z/m | defect/(mH) |
|---|---|---|---|---|---|
| 2 | 3 | 2 | 0.000 | 0.000 | — (no H) |
| 3 | 4 | 2 | 0.000 | 0.000 | 0.000, 0.000 (H=5,6) |
| 4 | 5 | 3 | 0.600 | 0.600 | 0.629, 0.650 |
| 5 | 6 | 4 | 0.667 | 0.667 | 0.619, 0.630, 0.667 |
| 7 | 8 | 5 | 1.125 | 1.125 | 0.864, 0.846, 0.833 |

Best |A|=m sets: q=4 {0,1,5,17,20}; q=5 {0,2,7,11,29,30};
q=7 {0,2,7,25,39,52,55,56}.

**Verdict:** the separation is real and exceeds the (1/2)mH bar where the
scale window exists: defect/(mH) ≥ 0.50 at q=7 (0.500–0.545 unconstrained,
0.83–0.86 constrained), ≥ 0.63 at q=4,5, vs exactly 0 for Singer cores; and
P_B/m, Z_B/m ≥ 0.60 at q=4,5,7 for |B|=m (target ≥ 1/2; q=7 gives 1.125).
Caveats: the H window barely separates from m at these q (e.g. q=7: m=8,
H=11–15, not m≪H); the concentrated sets are best-found by search, not
proved maximal; q=2,3 are degenerate (strips of width 1, defect 0 for the
strip-maximal |A|=m set at q=3).

## (3b) Strict concentration gap — NOT visible at q≤13

sup over units u and cyclic intervals I, |I|=s, of |uD∩I|/√q:

| q | s=q | s=q^{5/4} | s=q^{3/2}/log q |
|---|---|---|---|
| 2 | 2 (1.414) | 3 (2.121) | — |
| 3 | 2 (1.155) | 3 (1.732) | — |
| 4 | 2 (1.000) | 3 (1.500) | — |
| 5 | 3 (1.342) | 4 (1.789) | 3 (1.342) |
| 7 | 3 (1.134) | 4 (1.512) | 4 (1.512) |
| 8 | 4 (1.414) | 4 (1.414) | 4 (1.414) |
| 9 | 4 (1.333) | 4 (1.333) | 4 (1.333) |
| 11 | 4 (1.206) | 6 (1.809) | 5 (1.508) |
| 13 | 4 (1.109) | 5 (1.387) | 5 (1.387) |

(Independently re-verified at q=13, s=13: canonical D has 4 marks in an arc
of span 11, e.g. {160,168,169,171}; sup=4, ratio 1.109.)

**Verdict:** sup/√q exceeds 1 at every q≤13 on every rung of the ladder —
no strict gap a<1 is visible in the data, and no downward trend toward 1
appears from q=2 to q=13 (s=q column: 1.41, 1.15, 1.00, 1.34, 1.13, 1.41,
1.33, 1.21, 1.11). The (1+o(1)) SINGER-STRIP ceiling is not contradicted
(the o(1) is not small at q≤13), but the data gives no finite-q evidence
for a universal ε>0 with sup ≤ (1−ε)√q. If the strict gap holds, it only
emerges at larger q.

## Frobenius measurements — gap NOT visible at q≤16; climb at q^{3/2} YES

M_q(s)/√q, sup over units and arcs of span s. Trace Singer sets via
GF(q³) (q=2,3,4,5,7,8,9,11,13,16 built and verified perfect; q=16 matches
the binary fixture up to affine image). Frobenius symmetry verified
firsthand: multiplication by p preserves D for all ten q.

| q | s=q | s=q^{5/4} | s=q^{4/3} | s=q^{3/2}/log q | s=q^{3/2} |
|---|---|---|---|---|---|
| 2 | 1.414 | 2.121 | — | — | — |
| 4 | 1.000 | 1.500 | 1.500 | — | 1.500 |
| 8 | 1.414 | 1.414 | 1.414 | 1.414 | 2.121 |
| 16 | 1.250 | 1.500 | 1.500 | 1.500 | 2.000 |
| 3 | 1.155 | 1.732 | 1.732 | — | — |
| 5 | 1.342 | 1.789 | 1.789 | 1.789 | — |
| 7 | 1.134 | 1.512 | 1.512 | 1.512 | 1.890 |

(i) **1/√2 factor at s=o(q^{5/4}): NO at computable q.** Ratios at s=q
and s=q^{5/4} are 1.0–1.8, well above 1/√2≈0.707, with no downward trend
from q=2 to q=16. The Frobenius factor is asymptotic; the o(1) has not
kicked in at q≤16.
(ii) **o(1) at s≤Cq: NO trend visible.** M_q(q)/√q: 1.414, 1.000, 1.414,
1.250 (binary); 1.155, 1.342, 1.134 (odd) — flat ~1.0–1.4, not falling.
(iii) **Climb toward 1 at s→q^{3/2}: YES.** Ratio rises to 2.121 (q=8)
and 2.000 (q=16) at s=q^{3/2}, consistent with the averaging lower bound
M_q(s)/√q ≥ s(q+1)/(v√q) ≈ s/q^{3/2} → 1 at s=q^{3/2}.

## Extension obstruction — exact arithmetic, matches theory sharply

Feasibility of a power-of-p multiplier t with s/q < t and t^{J−1}·s < q^{3/2}
(raw), plus H-room with factor-2 margins (2·t^{J−1}·s ≤ H ≤ q^{3/2}/2,
marked `*`). s=⌊q^α⌋, exact BigInt comparisons. First feasible q:

| p | α | J=2 raw / margin | J=3 raw / margin | J=4 raw / margin |
|---|---|---|---|---|
| 2 | 11/10 | q=8 (t=2) / q=256 (t=2) | q=32 (t=2) / q=32768 (t=4) | q=256 (t=2) / none≤2²² |
| 2 | 8/7 | q=8 (t=2) / q=4096 (t=4) | q=64 (t=2) / none≤2²² | none≤2²² |
| 2 | 6/5 | q=16 (t=2) / none≤2²² | none≤2²² | none≤2²² |
| 2 | 5/4 | **none≤2²²** | none≤2²² | none≤2²² |
| 2 | 4/3 | none≤2²² | none≤2²² | none≤2²² |
| 3 | 11/10 | q=27 (t=3) / q=729 (t=3) | q=243 (t=3) / q=19683 (t=3) | q=6561 (t=3) / none≤2²² |
| 3 | 8/7 | q=27 (t=3) / q=59049 (t=9) | q=729 (t=3) / none≤2²² | none≤2²² |
| 3 | 6/5 | q=81 (t=3) / none≤2²² | none≤2²² | none≤2²² |
| 3 | 5/4, 4/3 | none≤2²² | none≤2²² | none≤2²² |

This pins the obstruction exactly as the theory predicts: J=2 works iff
α<5/4 (α=6/5 feasible from q=16; α=5/4 has an *empty* interval,
s/q = q^{1/4} = q^{3/2}/s, so no t at any q≤2²²); J=3 iff α<7/6
(α=8/7 feasible, α=6/5 not); J=4 iff α<9/8 (α=11/10 feasible from q=256,
α=8/7 not). The H-margin version needs much larger q (e.g. α=11/10, J=2:
raw q=8, margin q=256; J=3: raw q=32, margin q=32768) — the two-scale
squeeze is quantitatively severe, not just asymptotic. Non-monotonicity in
q (e.g. p=3, α=6/5, J=2: feasible at q=81, not at 243/729, feasible again
at 2187) is the sparsity of powers of p against the interval, as expected.

## Headline verdict

- **Identities (a)–(c): all verified** — (a) exact on Sidon, strict
  inequality on non-Sidon; (b) exact at matched modulus, off by exactly
  H²[1−(m²−m+1)/v] otherwise (derivation note must carry the hypothesis);
  (c) average exact, min_{t≠0} hits 0 for C≤2 at q≥7.
- **Inverse saturation (3a): separation confirmed** — concentrated sets have
  defect/(mH) ≥ 0.50 (up to 0.86–1.07) vs exactly 0 for Singer cores, and
  P_B/m, Z_B/m ≥ 0.60 at q=4,5,7 for |B|=m. This is the computational core
  of "saturation contradicts macroscopic defects", and it holds in the data.
- **Strict concentration gap (3b) and Frobenius deficit: NOT visible at
  computable q.** sup/√q > 1 everywhere at q≤13 (up to 2.12); M_q(s)/√q is
  flat ~1.0–1.5 at s≤q^{5/4} with no trend toward 1/√2 or toward 0. The
  asymptotic theorems are not contradicted (their o(1) terms are not small
  at q≤16), but the data provides no finite-q evidence for them — the gap,
  if real, emerges only at larger q. The climb back toward ratio ≥1 at
  s≈q^{3/2} is confirmed.
- **Extension obstruction: pinned exactly.** The (s,t,H) two-scale squeeze
  is feasible exactly below the predicted thresholds (α<5/4 for J=2,
  α<1+1/(2J) generally) and empty at/above them, with the α=5/4 boundary
  exactly empty; H-margins push feasibility to much larger q.

## Reproduction

```sh
cd research/sidon-three-defect
node cyclic-defect-replay.mjs            # full replay + measurements (~5 s)
python3 pr34-replay-extracted.py         # {'variance': 129, 'single cluster': 115827, 'joint cluster': 6450, 'cut/edit': 61627}
git show e4b47f8:research/sidon-three-defect/frobenius-cluster-deficit.mjs > /tmp/f.mjs
node /tmp/f.mjs                          # { overlap: 380313, packing: 191817, controls: 20727 }
```

No Lean builds run; no commits made; nothing outside
`research/sidon-three-defect/` touched.
