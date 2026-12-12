# Integer tangents for the same outer grid

**Status:** two fresh local warning-as-error builds of the exact committed Lean source passed on Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The source blob is `f82cbc4fa8cf9a58261da364d706a584d7253c0d`; both processes returned identical audit output. Three audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`; the two finite falsifier declarations use no axioms. See [the recorded local audit](audit.txt). Remote CI is recorded separately on the exact PR head. This does not prove the thirteen-stride matching theorem.

## Unconditional theorem

Let `S` index selected pairs `(u(a), z(a))` in finite natural-number sets `L × R`, with every element of `L` less than every element of `R`. Suppose

- each midpoint `v(a)` belongs to a finite set `B`;
- `u(a) + z(a) = 2 v(a)`;
- the selected differences `z(a) − u(a)` are all distinct.

Write `c = |S|`, `l = |L|`, `r = |R|`, and `b = |B|`. Then, **for every natural q**,

```text
2 q c ≤ min(l,r) (l r − c) + q(q+1) b.
```

The Lean declaration is `Erdos650Tangent.opposite_corners_tangent`. This is a finite-set theorem under the displayed hypotheses, with no conjectural input. It keeps the repeated-midpoint count and the distinct-difference inventory on the same outer grid.

The opposite-corner swap and collision-fiber partition are adapted from [#130 at 2b6d02a](https://github.com/Svyable/unsolved-math-lab/blob/2b6d02a1108ce898a26bfc9c0df38b37adc6b898/research/erdos-650-half-cut/HalfCut.lean). That module used only `q=2`. Here the lower bound on a fiber of size `d` is the complete integer tangent family

```text
d(d−1) ≥ 2 q d − q(q+1).
```

The difference of the two sides is `(d−q)(d−q−1)`, nonnegative for integer `d,q`. The code proves this by the two cases `d ≤ q` and `q+1 ≤ d`, sums over midpoint fibers, and uses the existing injective opposite-corner swap. No solver output is a premise.

## A new geometric obstruction

If `|L|=|R|=3` and `|B|≤6`, at most **seven** selected pairs can meet the hypotheses. The declaration is `three_by_three_at_most_seven`. The `q=1` estimate gives `2c ≤ 3(9−c)+12`, so `c≤7`.

This excludes every no-loss thirteen-stride Hall profile with `(l,m,r)=(3,6,3)`: the double-count estimate from #130 forces at least eight single-hit rows, while these rows satisfy the outer-grid theorem. The scalar profile `c=8,b=6,l=r=3` passes the earlier `q=2` estimate and fails `q=1`. A separate exact witness shows that `q=3` adds information beyond `q=1,2`.

The seven-pair bound is attained in the geometric abstraction: use `L={0,2,4}`, `R={30,32,38}`, and the selected pairs
`{(2,32),(0,32),(0,38),(2,30),(2,38),(4,30),(4,38)}`.
Their seven differences are distinct and their midpoints occupy five marks. This is a sharpness example for the geometric lemma, not a divisibility configuration or a Hall counterexample.

## Exact remaining wall

The relaxed profile

```text
(s,t,l,m,r,i,j,c,b) = (13,13,4,4,4,2,2,10,4)
```

satisfies the previous cut capacities and **every** new tangent. The declaration `thirteen_profile_survives_all_tangents` proves the last statement for arbitrary natural `q`, rather than a bounded sample. The surviving inequality is `20q ≤ 24 + 4q(q+1)`.

The independent Python enumeration reduces the 51 scalar profiles left by #130 to 39. This enumeration is computational evidence about the relaxation; it is not the Lean matching theorem. At `b≥1`, checking `0≤q≤2c` includes every possibly failing tangent because all larger `q` satisfy `q(q+1)b ≥ 2qc` automatically. The remaining work must relate actual multiple-hit rows to the same grid, or supply another arithmetic constraint. Optimizing this tangent parameter alone cannot remove the displayed wall.

## Reproduction and falsifiers

From the repository root:

```sh
python3 -O research/erdos-650-tangent/check.py
lean -DwarningAsError=true research/erdos-650-tangent/Tangent.lean
```

Set `LEAN_PATH` to the pinned Mathlib and dependency libraries, as in [the workflow](../../.github/workflows/erdos-650-tangent.yml). It checks the exact head, compiles in two fresh processes, compares the audit output, and accepts only the five expected declarations and standard axioms.

The Python controls cover 128 subsets of the seven-pair positive example, the empty configuration, both integer-tangent equality points, the independent `q=1` and `q=3` perturbations, and the surviving thirteen profile. Deleting difference injectivity falsifies the conclusion on a complete four-by-four grid: its sixteen pairs have only seven distinct differences and seven midpoints, and the `q=2` inequality fails. Computation and local verification are recorded separately from remote CI.

The original two-length Erdős #650 result is outside this change. The new code uses the proof plan of #130 with explicit hypotheses, and does not inherit a build result, matching theorem, or historical priority claim from that branch.
