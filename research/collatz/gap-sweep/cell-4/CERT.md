# Cell 4 — certification trace

Date: 2026-12-10. File: `CycleMin.lean` (Lean 4.36.0, core only, no Mathlib).

## Build

```
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 PATH="$HOME/.elan/bin:$PATH"
lean CycleMin.lean
```

- Exit code: **0**. No errors, no warnings.
- `grep -n "sorry\|admit" CycleMin.lean` hits only the header comment
  ("zero `sorry`"); there is no `sorry`/`admit` in any proof.
- Rebuild is standalone: single file, `import Init` only, no lake project,
  no network. `lean-toolchain` pins `leanprover/lean4:v4.36.0`.

## Axiom audit (`#print axioms`, output of the build)

| Theorem | Axioms |
|---|---|
| `cycleMin_mod_four` (C0: `n ≡ 3 mod 4`) | `[propext, Quot.sound]` |
| `cycleMin_climb_one_bound` (C1: climb-1 bound) | `[propext, Quot.sound]` |
| `cycleMin_not_11_mod_32` (C6 ℓ=1) | `[propext, Quot.sound]` |
| `cycleMin_not_123_mod_256` (C5) | `[propext, Quot.sound]` |
| `cycleMin_r2_h_le_three` (C4, `r=2`) | `[propext, Quot.sound]` |
| `cycleMin_r3_h_le_five` (C4, `r=3`) | `[propext, Quot.sound]` |
| `cycleMin_first_block` (C2: `(r,g)` table) | `[propext, Quot.sound]` |

Standard axioms only. No `Classical.choice` is even needed. No `sorryAx`.

Supporting certified lemmas in the same file (same audit class):
`iter_two_of_one_mod_four`, `block21`, `block31`, `five_of_11_mod_32`,
`eight_of_123_mod_256`, `r2_h4_descent`, `r3_h6_descent`,
`first_block_bound_aux`, `climb_iter`, `halve_iter`, `odd_pow_three`,
`two_mul_sub_one_mod_two`.

## Exact integer replay

`verify.py` (Python 3, exact integers, no floats): **ALL EXACT CHECKS PASSED**,
exit 0. Covers C1 (first-block table `r ≤ 8, g ≤ 6`, empirical = analytic),
C5 (4096 values each branch), C6 (exit-1 descent for `ℓ ∈ {1,2}`, failure
for `ℓ ≥ 3`), C2 (2,080,834 pairs), C4 (odd-`h` no-descent witnesses),
C2b (second-block descent).

## Environment quirks found (recorded so the next cell doesn't re-pay them)

This environment's Lean toolchains (v4.33.1 / v4.35.0 / v4.36.0, elan)
do NOT recognise, in single-file `lean` runs: the `lemma` keyword, the
`ℕ` notation, or the tactics `by_contra`, `set`, `conv_lhs`, `nth_rewrite`.
Use `theorem`, `Nat`, `by_cases`, and `congrArg`/calc instead. `omega`
cannot prove `(a*b) % 2 = 1` from `a % 2 = 1, b % 2 = 1` — use
`Nat.mul_mod`. `rw [h]` rewrites ALL occurrences of a subterm, including
inside itself (e.g. `r - k` inside `r - k - 1`) — use `congrArg` in a calc.
`import Init` must be the first line of the file.

## Coordinator status (read-only check, not this cell's work)

`~/workspace/collatz/pp0008-cert/` is now a lake project
(`src/Coalescence.lean`, `src/PP0008Cert.lean`, `lakefile.lean`); its
`src/Coalescence.lean` compiles exit 0 with 0 errors at the time of this
check and proves the coalescence identity (`coalescence`), the
least-nonterminating `g = 1` theorem, and the envelope. An earlier snapshot
of that file did not compile (it used `lemma`); it has since been fixed by
that track. This cell does not duplicate any of it.

## What is NOT certified here

- C3 in full generality (`h < 4r+2` via the collapse `y_k` formula) — the
  `y_k` formula is the coordinator's bridge certification; only the `r=2,3`
  cases are proved directly here.
- The meeting half (odd-`h` bridge, exit-valuation-3 exclusion, Theorem B,
  `n ≢ 2 mod 3`) does not transfer to cycle minima — see `SPEC.md` §4.
  That is a proved limitation of the argument shape, not a gap in this file.
- Nothing here solves Collatz or goes to Palomar.
