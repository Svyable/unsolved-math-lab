# Cell 1 — Collatz gap sweep: the even-valuation exit

**Status: shape found, M2/R2 Lean-certified; the exit is closed as a procedure on
9,123/9,123 tested instances. Uniform termination of the iteration is the pinned
open next lemma. This is a certified reduction-step deliverable — NOT a solved
conjecture, NOT for Palomar.**

## Files

- `SPEC.md` — the pinned spec: the exit, the twin-fork/funnel shape,
  the exact M2/R2 statements, the smaller-origin scope, the bottled obstruction
  (n = 103), the iterated bridge, sweep results, and the open next lemma.
- `EvenExit.lean` — self-contained core-Lean-only certification of M2 (`second_meeting`),
  R2 (`recursion_step`), the twin lemma, witness extraction, and the (1,1)-chain
  formula. `import Init` only; Lean 4.36.0; exit 0, zero sorry, standard axioms only.
- `explore_exit.py` — §1/§2 sanity replay + M2/R2 verification on 6,123 exits +
  smaller-origin scope + cascade classification.
- `iterate_stats.py` — iterated-bridge sweep (6,123 structured + 3,000 random) +
  iteration-count distribution + special branches.
- `lean-toolchain` — `leanprover/lean4:v4.36.0` (pin for reproducible builds).

## Verify

```sh
cd cell-1
export PATH="$HOME/.elan/bin:$PATH"
lean EvenExit.lean        # exit 0, no errors/warnings; #print axioms at the end
python3 explore_exit.py   # M2/R2 on 6,123 exits
python3 iterate_stats.py  # iterated bridge on 6,123 + 3,000 instances
```

## Sources

- PP-0008 note: Svyable/postprint `6cce04ff`,
  `research/collatz-arbitrary-climb-coalescence-20261209.md` (PR #12).
- Bridge note: Svyable/postprint `723090fa`,
  `research/collatz-one-halving-bridge-20261209.md` (PR #12).
- Principia stays blocked and separate; nothing here touches it.

## Next lemma (open)

Uniform termination of the F-iteration: for every n satisfying R(n) whose §1 exit
is even-h, the F-iteration from its exit lands on an origin < n in finitely many
steps. See §6 of `SPEC.md`.
