# Single-insertion rigidity: verification note (Sven item #7)

Status: **written + replayed, Lean pending** (Lean build not yet run — see §5).
No improved Erdős #30 bound is asserted. No Palomar.

## 1. Location of the written matching argument

The 2.53% figure is the **integrated** version of the matching argument, not
the single-threshold version:

- Repo: `Svyable/unsolved-math-lab`, branch `research/sidon-three-defect-stability`
- Commit: `f2ca19b4ce604aa3f570b3332501072c819751fe`
  ("Strengthen Singer insertion rigidity by integrating the matching witness costs")
- File: `research/sidon-three-defect/INSERTION-INTEGRATED.md`
  (35 lines; a verbatim copy is `INSERTION-INTEGRATED-source.md` in this directory)
- Finite replay: `research/sidon-three-defect/insertion-integrated.mjs`
  (copy: `insertion-integrated.mjs` in this directory)

The earlier single-threshold version lives elsewhere and gives a *different*
constant — do not confuse them:

- Repo: `Svyable/formal-conjectures`, branch `research/cyclic-defect-edit-stability`,
  head `a3f9f400b78a633896222b2c41f8f7d6485aab2e`
- `research/insertion-matching-rigidity.md` (commit `a7cc9df62a78b96f932aade1b9d923ae80c7d9b2`,
  "Research: single-insertion matching forces linear Singer deletions") proves
  `d ≥ m/72 − 7Δ/9`, i.e. floor `1/72 ≈ 1.389%`, and
  `research/InsertionMatchingRigidity.lean` (head commit `a3f9f40`) formalizes
  only its wrap geometry + final arithmetic, with matching/discrepancy as
  hypotheses. The 2.53% figure does **not** come from that document.

## 2. Pinned statement (every term pinned)

Let `D ⊂ {0, …, v−1}` be a perfect cyclic difference set, `m = |D|`,
`v = m² − m + 1`, cut into `[0, v)`. Let `x ∈ [0, v)` be an integer outside
`D` ("same circumference" = the insertion does **not** extend the ambient
circumference `v`; `x` is placed inside the existing interval). Let `B ⊆ D`
be retained with `d = m − |B|` deletions, such that `B ∪ {x}` is linear
Sidon. Let `Δ` be the largest absolute interval count error of `D` from
continuous uniform density `m/v`, and `γ = max(x/v, 1 − x/v)`. Then

    (m − 4d − 4Δ)₊² ≤ 8m [(2 + |2x/v − 1|) Δ + 4γd].

In particular, uniformly in the cut and in `x`,

    d ≥ ((5 − 2√6)/4 − o(1)) m ≈ (0.025255 − o(1)) m.

"Deletion floor" = the asymptotic lower bound on the deletion ratio `d/m`
forced by a single insertion: any repair needs at least ~2.53% of the marks
deleted. "Single-insertion rigidity" = this statement: one insertion into a
Singer core forces linearly many deletions. It rules out `o(m)`-deletion
repairs in the insertion regime; it does not rule out arbitrary near-extremal
Sidon sets and proves no new Sidon coefficient.

Hypotheses the argument needs: (i) `D` perfect cyclic difference set;
(ii) `x ∉ D`, `x ∈ [0, v)`; (iii) `B ∪ {x}` linear Sidon (integer sums
unique); (iv) the Fourier estimate `Δ = O(√m log v) = o(m)` for the
asymptotic conclusion (the finite inequality itself needs no bound on `Δ`).

## 3. Firsthand verification (this note's author, Dec 10, 2026)

Independent replay: `insertion-rigidity-replay.py` (stdlib only, exact
integer/rational arithmetic where the claim is exact; 50-digit `Decimal`
only for the irrational constant). Log: `replay.log`. **All checks pass,
exit 0.** The author's own replay (`insertion-integrated.mjs`) was also
re-run: log `author-replay.log`, exit 0, counts exact.

What was checked, step by step:

- **A. The constant.** `(5 − 2√6)/4 = 0.0252551286084… = 2.52551286…%`,
  which rounds to **2.53%**. The 2.53% figure **reproduces exactly** — it is
  the smaller root of the integrated quadratic, not the `1/72` constant.
- **B. Quadratic algebra.** `(1 − 4δ)² ≤ 32δ ⟺ 16δ² − 40δ + 1 ≤ 0`;
  discriminant `1600 − 64 = 1536 = 16²·6`; roots `(5 ± 2√6)/4 ≈ 0.0252551`
  and `≈ 2.474745`; the smaller root satisfies the equality exactly
  (`(2√6 − 4)² = 40 − 16√6 = 32·(5 − 2√6)/4`, checked symbolically).
  Since the larger root exceeds `1/4`, any `δ < 1/4` satisfying the
  inequality has `δ ≥ (5 − 2√6)/4`.
- **C. Threshold integral.** `∫₀^∞ (A − 4mt)₊ dt = A²/(8m)` verified
  symbolically (exact `Fraction` arithmetic, several `(A, m)` values).
- **D. Matching facts.** On every Singer fixture `q = 2, 3, 4, 5, 7`
  (`v = 7, 13, 21, 31, 57`), every cyclic cut, every `x ∉ D`: perfect
  difference coverage, involution `y ↦ u`, distinct witnesses, wrap
  alternatives (`gap ∈ {V, −V}`), same-side condition, `g`-orbit identity,
  discrepancy potential bound `V|Σg| ≤ (2V + |2X − V|)·dv`. Counts:
  **fibers 4049, orbits 16983** — exactly the counts claimed in the `.md`.
- **E. Threshold-count lemma** (the new step vs the `1/72` version):
  `#{vertices with τ ≤ t} ≤ 4tm + 4Δ` checked at grid `t = r/20`,
  `r = 0…10`, on every fiber, in exact rational arithmetic.
- **F. Integrated finite inequality** on every survivor subset (masks whose
  fully-retained orbits all wrap — the all-intact-orbits-wrap relaxation):
  **accepted 526253** — exactly the claimed count. No failures.
- **G. Character identity** `|Σ_D χ|² = m − 1` for nontrivial characters,
  verified numerically (`k = 1, 2, 7`, `v = 57`), supporting the Fourier
  `Δ = o(m)` step (the general Fourier estimate itself is a standard
  written argument, not re-proved here).

Hand re-derivation of the analytic chain (checked line by line against the
`.md`): threshold count `4tm + 4Δ` ✓ (extreme witness intervals
`[0, tv) ∪ ((1−t)v, v)` hold `≤ 2tm + 2Δ` marks; `≤ 2` vertices per
witness); integration gives `v(m − 4d − 4Δ)₊²/(8m)` ✓ (zero crossing at
`t = A/(4m) ≤ 1/4`); non-intact penalty `−4γdv` ✓ (`g ≥ −γv` on both sides
of `x`); discrepancy bound `(2v + |2x − v|)Δ` ✓ (total variation of `g`
is `2v + |2x − v|`, integral of `g` is zero); comparison and division by
`m²` give `(1 − 4δ)² ≤ 32δ` in the limit ✓ (using `γ ≤ 1`,
`(2 + |2x/v − 1|) ≤ 3`).

No discrepancy found. The only earlier-version trap is the constant:
`1/72 ≈ 1.389%` (single threshold) vs `(5 − 2√6)/4 ≈ 2.5255%`
(integrated thresholds) — an improvement factor of ≈ 1.82 from using all
witness thresholds.

## 4. Lean formalization (this PR)

- `InsertionRigidity.lean` — the analytic comparison, proved from explicit
  hypotheses (no `sorry`):
  - `upper_wrap_geometry`, `lower_wrap_geometry`, `upper_orbit_sum`,
    `lower_orbit_sum` (wrap geometry, `linarith`);
  - `card_filter_lt_le`, `sum_card_filter_eq`, `grid_sum_ge`,
    `sum_ge_of_threshold_count` (discrete layer cake: from the
    threshold-count hypothesis, `∑ τ ≥ (A − 1)₊²/(8m)`;
    the `−1` is grid discretization loss, `O(1/m)` after scaling);
  - `integrated_squared_bound` (the squared inequality, with the `−1`
    carried: `(m − 4d − 4Δ − 1)₊² ≤ 8m[(2 + |2x/v − 1|)Δ + 4γd]`);
  - `asymptotic_floor` (closed form with explicit error:
    `d/m ≥ (5 − √(24 + 32ε + 2/m))/4` given `Δ ≤ εm`, `ε ≤ 1/4`,
    `m ≥ 2`, `γ ≤ 1`, `|2x/v − 1| ≤ 1`);
  - `sqrt24_eq`, `deletion_floor_bounds`
    (`0.02525 < (5 − 2√6)/4 < 0.02526`, i.e. `2.5255…%`).
- `InsertionMatching.lean` — the pure matching combinatorics from the
  perfect-difference hypothesis (no `sorry`): `diff_pair_exists_unique`,
  `matching_involution_step`, `unordered_sum_unique`, `witness_unique`,
  `witness_ne`.

Explicitly NOT proved in Lean (stated as hypotheses, labelled in the file):
the intact-orbit counting assembly, the threshold-count estimate, and the
discrepancy summation-by-parts bound are the hypotheses `hcount`, `hpot`,
`hdisc` of `integrated_squared_bound`; the Fourier estimate `Δ = o(m)` is
the hypothesis `Δ ≤ εm` of `asymptotic_floor`. The Lean theorems are
therefore unconditional *given* those written inputs. The remaining work to
a fully unconditional Lean theorem is exactly: formalize the matching
counting assembly, the summation-by-parts discrepancy lemma, and the
character-sum bound `Δ = O(√m log v)`.

## 5. Lean build status

**Pending.** The machine is contended (15 Lean/`lake env` processes from
other burners running at the final check, load average 9.1/16.8/16.1);
per the task's sequencing rule the build was not started while other
burners' builds are running. What remains: one `lake env lean` run of each
file against a Mathlib checkout (Lean 4.35.0-rc2, as used by
`DefectTransport.lean` in this lane), plus the `#print axioms` audit.
Until that run passes, the 2.53% floor is **written + replayed, Lean
pending** — do not cite it as Lean-checked and do not use it to retire
construction lanes.
