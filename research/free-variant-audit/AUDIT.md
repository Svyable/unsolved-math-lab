# Free-variant proposal audit — Dec 11, 2026

Proposal: 31 `sorry` theorems + 2 `sorry`-defined answer placeholders across
Erdős 1005 / 650 / 123 / 351 / 629, claimed absent from Formal Conjectures
(FC) and Palomar.

## Verdict

**Not a free batch.** The names are new, but the mathematics is mostly
classical, already in FC under other names, open, or — in one case —
false as stated. Exactly three statements are elementary and are proved
in `Audit.lean` (Lean 4.35.0, Mathlib v4.35.0, standard axioms, zero
sorry): `Erdos123.snug_implies_antichain`, `Erdos650.scale_mono`,
`Erdos629.multipartite_antitone`. Labels: classical formalization /
structural lemmas, **not novel mathematics, not novel resolutions**.

Duplicate checks: FC declaration names verified live via GitHub API
Dec 11 (1005: main + `variants.constant`; 650: parts.i/ii, suranyi,
selfridge; 123: main, 3-5-7, powers_2_3, 2_3_5_snug; 351: main, X,
X_sq; 629: main, ert_bounds, property_b, radhakrishnan_srinivasan,
n_two, n_three, hmt_recursion). Palomar: prior full scan (2,577
entries, theorem-name match) found only
`erdos_650.variants.erdos_suranyi` = PALOMAR-2026-12-04-000087 among
these targets; the invented variant names below are absent, but several
are mathematical duplicates of FC statements (flagged DUP).

## 1005 — Farey (definitions copied exactly from FC: good)

| Statement | Truth | Status |
|---|---|---|
| mayer_tendsto_atTop | true, classical (Mayer 1942) | corollary of exact formula; hard formalization |
| erdos_1943_linear_lower | true, classical | same |
| van_doorn_lower_bound (1/12) | true, van Doorn 2025 | same |
| van_doorn_upper_bound | true, van Doorn 2025 | construction; medium-hard |
| van_doorn_exact_ge_92 | true per Wang–Xie–Zhao exact formula (2026, computer-assisted) | attribution in proposal incomplete ("Zhao"); unrefereed-paper label required |
| zhao_exact_formula | true per same paper; exceptions `{7,9,11,15,19,23,25,27,31,35,39,49,51,63,91}`, `U-2` at 15, 27 | analytic + finite verification to ~5.5M; very hard formalization, not free |

## 650 — matching multiples (`fScale 2` = FC `f`: good)

| Statement | Truth | Status |
|---|---|---|
| vlt_rectangular_upper `f(st) ≤ s+t` | true corollary of exact formula `min(m,⌈2√m⌉)` + AM–GM | not obviously a stated VLT theorem; medium via importing exact-formula proof (license check) |
| exact_ge_four | true | **DUP** of FC parts.i (min simplification for m ≥ 4) |
| max_element_equiv | true, elementary (worst case N = max A; longer interval only helps) | next easy Lean target, same sSup pattern as scale_mono |
| scale_lt_two (1<c<2 ⇒ f=1) | true, VLT remark | needs max/N equivalence first; medium |
| scale_two_to_three | true, VLT remark (proofs go through 2≤c<3) | c=2 case is FC main; hard import |
| scale_mono | **true, proved here** | `0 < c₁` hypothesis unnecessary |
| scale_three_value | **open**; `scaleThreeAnswer` defined by `sorry` | placeholder is meaningless as stated — kill, do not ship |

## 123 — d-complete (IsSnug/PairwiseCoprime copied from FC: good)

| Statement | Truth | Status |
|---|---|---|
| erdos_lewin_two_bases_iff | **unverified as stated**: literature classification (Erdős–Lewin 1996) is for *coprime* bases; proposal drops coprimality (e.g. (2,6), (2,10) not covered by citation) | needs extra non-coprime argument or restore hypothesis; do not ship as known |
| yu_chen_strong_2_3 | true via min-summand bounds f(n)→∞ (Yu–Chen 2022 and later) | attribution simplified; hard |
| strong_three_bases | **open** (stronger than main 123, whose 2026 resolution is a claim + Alexeev formalization) | not free |
| snug_three_bases | **open** generalization of FC `powers_2_3_5_snug` (research open) | not free |
| snug_implies_antichain | **true, proved here** | ε=1 sharp: {2,4} not 1-snug (boundary control in file) |

## 351 — strong completeness (imageSet copied from FC: good)

| Statement | Truth | Status |
|---|---|---|
| monomial (X^k, k≥1) | true corollary of FC main (research solved, formal_proof plby) | **DUP** math; easy only if importing that proof (license check) |
| scaled_reciprocal (c≠0) | **unverified** — no literature found for arbitrary rational P and c<0 | likely open; do not claim |
| linear_denominator | **unverified** similarly | likely open; do not claim |
| reciprocal_power_not_strongly_complete (k≥2) | true, elementary tail argument: delete n≤N values, remaining fractional parts sum in (0,1) | genuinely new variant; medium formalization |
| higher_degree_denom_not_strongly_complete | true plausibly, same tail/sign argument (|Q(n)|→∞, eventual constant sign) | medium-hard formalization |

## 629 — list colouring (own χ_L in ℕ∞; equivalence to Mathlib/FC χ_L in ℕ not proved — required before FC/Palomar use)

| Statement | Truth | Status |
|---|---|---|
| n_four_le_40 | true, HMT recursion + n(2)=6 | **DUP** math via FC hmt_recursion/n_two |
| n_six_le_304 | true, recursion + n(4)≤40 | same |
| n_four_value | **open** (23≤n(4)≤40 literature; recent claims raise lower bound, unrefereed); `nFourAnswer` sorry-defined | placeholder meaningless — kill |
| complete_bipartite_eq | true structural (complete the bipartition; transport Fin a ⊕ Fin b) | medium formalization |
| complete_bipartite_3_choosable | **FALSE as stated**: K_{4,19} (hence K_{4,20}) is not 3-choosable; threshold for a=4 is b≤18, not 20. Other thresholds (26, 12, 10) match known K_{3,27}, K_{5,13}, K_{6,11} obstructions | falsifier; fix 20→18 before any use |
| strictMono n | true elementary-ish (delete a vertex, χ_L drops ≤1) | medium formalization |
| exponential_growth_rate | true from ERT bounds 2^{k-1}<n(k)<k²2^{k+2} (FC ert_bounds) | analysis formalization, medium |
| multipartite_antitone | **true, proved here** | nonempty witness K_{k+1,(k+1)^{k+1}} transported to Fin (q+q^q); r=2 case is rfl |
| ohba_diagonal_lower_bound | true, Noel–Reed–Wu (Ohba) | hard theorem import, not in Mathlib |

## Repos / PRs (checked Dec 11, before this audit)

- Svyable/erdos-1005 PR #1 open; Svyable/erdos-351 PR #1 open;
  unsolved-math-lab PR #95 (650 Selfridge) open draft.
- Svyable/erdos-650, erdos-123, erdos-629 exist; no PRs listed at check.
- This audit: fresh clean-room directory, no flagged local checkouts built.
- No Palomar submit, no upstream PR (Sven clicks).

## Next flips, ranked

1. Fix K_{4,20}→K_{4,18} threshold; prove χ_L equivalence (ℕ∞ own def vs Mathlib).
2. `max_element_equiv` (650) — same sSup pattern, elementary.
3. 351 negative variants — elementary tail argument, genuinely new rows.
4. Restore coprimality in two-bases iff or prove non-coprime cases.
5. Kill sorry-answer placeholders (650 scale_three, 629 n_four) from any batch.
