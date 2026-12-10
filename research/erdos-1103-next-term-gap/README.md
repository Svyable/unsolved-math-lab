# Erdős #1103: next-term gap (squarefree sums)

Problem: [erdosproblems.com/1103](https://www.erdosproblems.com/1103) (open). Every `n ∈ A + A` is squarefree; how fast must `A` grow?
This folder works on the user's steer: bound how soon the next legal term appears, rather than adding another density bound.

* [`NEXT-TERM-GAP.md`](NEXT-TERM-GAP.md): frozen statement, verified sources, Theorem G (written), the target Lemma S
  (conjectural), computations and the gap register.
* [`REFEREE-GAP.md`](REFEREE-GAP.md): uniform window-count strengthening, realizable residue profiles, and the separate Bonferroni obstruction.
* [`GLUING-AND-LI.md`](GLUING-AND-LI.md): Theorem R (rigidity of saturated patterns, Lean-checked core) explains why pasting finite blocks by translation stalls at `exp(O(√j))`. Theorem C (conditional on hypothesis LI) gives `a_j ≤ exp((c₀+o(1))√j/log j)`, beating Tao's pasting heuristic. Exact LI evidence is included.
* [`lean/Erdos1103Rigidity.lean`](lean/Erdos1103Rigidity.lean): four lemmas (`cover`, `mem_iff_of_saturated`, `eq_zero_of_add_eq`, `glue_unique`), Lean-checked locally with standard axioms only.
* `glue_shifts.py`, `legal_count.c`, `li_ratio.py`: exact gluing-shift counts and dyadic legal-extension counts. Outputs are `glue_shifts_seed*.out`, `legal_counts.txt` and `li_ratio.out`; `legal_count` runs in about 35 s with `-fopenmp`, using a 1 GB bitmap.
* [`lean/Erdos1103GapLemmas.lean`](lean/Erdos1103GapLemmas.lean): six support lemmas, **Lean-checked locally** against
  Lean v4.36.0 / Mathlib `fc4f59e577`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), no `sorry`.
  There is no Lean CI in this repo; replay with `lake env lean lean/Erdos1103GapLemmas.lean` inside any Mathlib project at that
  commit.
* `greedy.c`: exact greedy sequence. `gcc -O2 -o greedy greedy.c && ./greedy 4000000000 > g.txt` (about 1 minute and 1 GB RAM)
  gives 1543 lines, SHA-256 `6b46a743f8ff10fe181de05b2113a66dbf94e8fec6ac67af0eab51d8b9d3fb4c`.
* `gap_stats.py g.txt 3000`: normalised gaps `g_k δ(A_k)` (floating point; heuristic evidence only). The output is in `gap_stats.out`.
* `smallprime_gap.c`: exact maximal gaps of the small-prime sieve set. `./smallprime_gap g.txt 1543 13` takes about 2 seconds,
  and `z = 17` about 11 minutes.
* `theorem_g_constants.py`: evaluates Theorem G's explicit `E₁(k)`.

Labels: Theorem G and Corollary G′ are **written** (proof on paper, self-audited forward and reverse, not refereed). Lemma S is
**conjectural**. Nothing here solves #1103, and no novelty is claimed for Theorem G (see the gap register).
