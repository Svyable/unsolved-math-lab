# CERT — Cell 1 (even-valuation exit): build + axiom-audit trace

Date: 2026-12-10. Toolchain: `leanprover/lean4:v4.36.0` (pinned by `lean-toolchain`).
`lean`/`lake` live in `~/.elan/bin` (not on PATH); run with
`export PATH="$HOME/.elan/bin:$PATH"`.

## Lean build

```sh
cd research/collatz/gap-sweep/cell-1
lean EvenExit.lean
```

Result: **exit 0, no errors, no warnings.** Zero `sorry` / `admit` / custom `axiom`
(grep confirms the only matches are a doc comment and the `#print axioms` lines).
Core Lean only (`import Init`); no Mathlib.

## Axiom audit (`#print axioms`, end of `EvenExit.lean`)

```text
'second_meeting' depends on axioms: [propext, Quot.sound]
'recursion_step' depends on axioms: [propext, Quot.sound]
'twin_halving_ge_two' depends on axioms: [propext, Quot.sound]
'exists_witness_of_four_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All within the standard set `{propext, Classical.choice, Quot.sound}`.

## Python replay

```sh
python3 explore_exit.py    # exit 0
python3 iterate_stats.py   # exit 0
```

- §1/§2 sanity replay matches the bridge note's counts exactly.
- M2/R2 verified on all 6,123 structured exit instances.
- Iterated bridge: 6,123 structured + 3,000 random = **9,123/9,123 closed**
  (descent 3,034; round-0 smaller-origin meeting 241; iterated meeting 5,848);
  0 cycles, 0 runaways. Iteration counts 0–44; max composed step-count 517;
  max intermediate w/n ratio 7.75×10¹¹ (at n ≈ 2.67×10²⁰, 44 iters).

## Environment quirks found while certifying (core-only Lean 4.36.0)

- `set` is **not** a core tactic (Mathlib-only): "unknown tactic". The two main
  theorems use explicit `(gm - 2) / 2` terms instead of abbreviations.
- `le_refl` is not a core identifier; use `(by omega : x ≤ x)`.
- `Nat.add` recurses on the second argument, so `0 + n` is not definitionally `n`;
  `iter_add`'s zero case is closed by `simp [iter]`, not `rfl`.
- `omega` cannot see through `3 * 2^(gm-1) * B` (it splits the atom); the
  `z`-formula first proves the parenthesized form, then converts by `ac_rfl`.
- `witness_pos` needs `u' ≥ 1` as an explicit hypothesis: without it, `hwit`
  is satisfiable with `u' = 0, B = 0` and the un-subtracted equation is false.
  All call sites discharge it from `u' % 2 = 1`.
- `ℕ` notation is unavailable in core-only files; use `Nat`.
