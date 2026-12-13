# Erdős #782: quantitative square-rectangle bridges

Given a side length K at which no K-by-K integer square-sum rectangle exists:

- A cube with nonzero signed generators is impossible in every dimension d ≥ 2(K−1).
  Each generator creates a new extreme subset sum when inserted. Splitting the directions
  into two disjoint groups of K−1 yields two sets with at least K distinct partial sums.
- A square quasi-progression at gap spread C is impossible at length
  (K−1)(C+1)^(K−1)+K. Colour starts by the K−1 successive excess gaps. Pigeonhole
  gives K starts with identical window shapes, hence a K-by-K rectangle.

These are quantitative strengthenings of the adapters stated in Peilin Liu's JSP642, not
numerically explicit bounds on the maximum dimension or length. In particular, we do not
compute K. Liu already supplies the qualitative resolution of both exact questions via
SquareGrid and OpenAI's uniform-forms theorem. No priority claim for those answers.
The generated-set/closed-invariant framing was inspired by Dao42 (Tuomo Kiiskinen and
Claude, pin 745cc46d48b08a2cacc2753bbeac0c94983cbe9e); no Dao42 code is included.

## Replay

The standalone adapter passed Lean 4.33.1 with Mathlib
0df444a360eaa60ab8c11dca51a86af692955474 and warnings fatal; all five
axiom reports were propext, Classical.choice, Quot.sound. Run
`lake env lean -DwarningAsError=true Erdos782Bridge.lean` in a pinned
Mathlib project (with this source available).

For end-to-end composition, check out the Apache-2.0 donor
`peilinliu66-dev/jsp-000737-lean` at
`b9d5d0840dff05ca21088735f99836291af8c8a6` (Lean v4.34.1;
Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612). Copy both Lean files
into the project root. In that checkout run:

```sh
lake exe cache get
lake build +JSP642:olean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/Erdos782Bridge.olean Erdos782Bridge.lean
lake env lean -DwarningAsError=true VerifyBridge782.lean
lake env lean -DwarningAsError=true Verify782.lean
```

The separate executable controls run with `python3 check.py` and cover
55,987 signed vectors, 1,116 exact-threshold gap sequences, and zero-generator
and below-threshold controls. These controls do not replace Lean.
