# Three-row matching grid criterion

**Scope: unconditional Lean lemma, not a rank-eight matching bound.** The motivating case is the no-three-disjoint-edges problem at rank 8 on 25 vertices. Bence-Muk's [Remark 6.1](https://arxiv.org/pdf/2612.17085v1#page=7) already treats rank 7 by exact certificates and is not re-proved here.

Split the first `3r` vertices into consecutive three-point blocks, using indices from zero. A decrement label chooses position 1 rather than 2 in every marked block. For three labels, `Packing` asks for three disjoint increasing rank-`r` rows, with each row coordinate at most the corresponding generator coordinate. This is precisely componentwise domination in the shifted order on the grid generators; the surrounding non-grid LP is not modeled.

- `MatchingGrid.packing_iff`: the packing exists exactly when each block has a label that allows its maximum.
- `MatchingGrid.grid_matching_free_iff`: a family of grid generators has matching-free down-closure exactly when every three labels, repetitions allowed, share a decrement.

The forward construction permutes three positions separately in each block. For the other direction, a common decrement in block `j` puts all `3(j+1)` row positions through that block among just `3j+2` vertices, contradicting injectivity. This gives a Lean bridge for deriving the layer cuts. It does not yet prove the sharp layer counts or an LP bound at rank 8.

## Replay

Use Lean `v4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. From a built checkout of that Mathlib package, run:

```sh
lake env lean -DwarningAsError=true /absolute/path/to/MatchingGrid.lean
```

Local verification on the stated pins: exit 0 with warnings as errors. Both target declarations print only `propext`, `Classical.choice`, and `Quot.sound`. No admitted or native proof steps.
