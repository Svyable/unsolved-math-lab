# Split midpoint energy for the thirteen-element frontier

The current certified open-3N result is f₃(m)=m for every m≤12. It is in the parent commit [2b6d02a](https://github.com/Svyable/unsolved-math-lab/commit/2b6d02a1108ce898a26bfc9c0df38b37adc6b898). Exact-head [run48981644403](https://github.com/Svyable/unsolved-math-lab/actions/runs/48981644403) passed seven declaration/axiom checks, including fScale_three_of_le_twelve, with only propext, Classical.choice and Quot.sound. This extension does not claim f₃(13)=13.

## New finite bridge

For a finite set C of rows with marks (uₐ,vₐ,zₐ), assume uₐ∈L, zₐ∈R, every left mark is below every right mark, uₐ+zₐ=2vₐ, and the outer differences zₐ−uₐ are distinct. Let B₀,B₁ be disjoint sets of midpoint marks. Put c=|C|, cᵢ=|{a∈C:vₐ∈Bᵢ}|, l=|L| and r=|R|.

For every q₀,q₁∈ℕ,
```
2 q₀ c₀ + 2 q₁ c₁
  ≤ min(l,r)(lr−c) + q₀(q₀+1)|B₀| + q₁(q₁+1)|B₁|.
```

The proof applies n(n−1)≥2qn−q(q+1) to the two midpoint inventories separately. Their ordered collision families are disjoint. Swapping opposite corners injects these collisions into repeated differences on the same outer grid. The distinct selected outer differences leave total collision capacity at most min(l,r)(lr−c).

The opposite-corner map and upper capacity are adapted from the parent's opposite_corners. The extension retains the midpoint partition and allows an independent integer tangent q in each part. Consecutive marks vₐ=uₐ+a and zₐ=vₐ+a supply the distinct-gap hypothesis because zₐ−uₐ=2a; arithmetic_split_energy records this step.

## Consequence for thirteen

Use the parent's notation: t is the number of strides with a right crossing, l,m,r the three band sizes, i,j the two midpoint-half sizes, and c the single-middle-hit count. Split c=a+b. The crossing inventories give
```
t ≤ jr+a,  t ≤ li+b.
```
The lower midpoint inventory has size i. The upper has size at most j−(13−t), since a lost right crossing forces the upper boundary mark and a single-middle-hit row cannot use it.

The split energy family excludes nineteen of the fifty-one profiles that passed the old pooled cost. SplitProfile lists all nineteen and uses one exact tangent witness per row. The accompanying checker derives the old frontier independently and verifies that thirty-two profiles remain. For example (t,l,m,r,i,j,c)=(13,4,4,4,2,2,10) survives this scalar relaxation. The new [saturation argument](SymmetricSaturation.md) excludes that profile in the actual crossing geometry using intermediate-multiple closure on both fully occupied grids. This exclusion is written and independently reviewed, but not yet formalized; the scalar negative control and the checker result of thirty-two remain unchanged.

A simple new exclusion is (12,3,7,2,4,3,6). All six single-hit rows must lie in the lower midpoint half, which has only four marks. All six outer cells are already occupied by distinct differences, so the opposite-corner map leaves zero midpoint collisions. This would inject six rows into four marks.

## Integer capacity and arithmetic saturation

[IntegerFiberCapacity.md](IntegerFiberCapacity.md) sharpens the outer-grid
collision budget using integer fiber sizes. Sixteen cells with at least
eleven occupied differences, each of multiplicity at most four, permit
at most eighteen ordered collisions. Eleven midpoint rows on four marks
require twenty. The Init-only candidate FiberRemainder.lean records this
finite arithmetic implication, a sharp histogram, a ten-value falsifier,
and the resulting midpoint contradiction.

The exact refinement removes three c=11 profiles from the existing
thirty-two, leaving twenty-nine scalar profiles. An independent bounded
enumeration confirms this reduction and the sharp histogram.

The [symmetric](SymmetricSaturation.md) and [skew](SkewSaturation.md)
written saturation arguments exclude the three c=10 profiles with band
sizes (4,4,4) and all thirteen right crossings. These have been
independently reviewed but are not Lean-certified. Together the written
arguments leave twenty-six profiles. The complete Hall theorem and the
new actual-grid transports remain unproved in Lean.

The combined written result excludes the entire (4,4,4) band family when
all thirteen right crossings are present: crossing capacities force
c≥10, pooled energy gives c≤11, and the two mechanisms cover both cases.

## Evidence and bridge ledger

- SplitMidpoint.lean: general Finset energy inequality and the arithmetic-stride wrapper.
- SplitProfile.lean: pure-core integer elimination of the explicit nineteen profiles, with a pooled-model boundary and a surviving-profile control.
- FiberRemainder.lean: exact sixteen-cell/eleven-value collision bound, sharpness, ten-value falsifier, and midpoint contradiction. Its finite histogram statement does not assume or assert the missing actual-grid transport.
- check.py: exact finite arithmetic, actual-window checks, a sharp grid, and hypothesis-deletion falsifiers. It is not a premise of a Lean declaration.
- This checkpoint is a Lean candidate until its named compilation and axiom audit pass. Do not infer a green build from the presence of source.
- The full real-window statement through twelve belongs to the parent source and its cited run. This extension has not completed thirteen.
- A direct Lean transport from every actual thirteen-element Hall witness to all split-profile variables remains to be assembled. The generic row bridge is explicit; the missing transport must not inherit proof status from the parent's Hall theorem.
- Novelty is provisional. No external priority or registry claim is made.

## Reproduction

Use Lean4.33.1 and Mathlib0df444a360eaa60ab8c11dca51a86af692955474, as in the workflow. Run the checker with Python optimization enabled, compile both Lean files with warnings as errors, and audit each named declaration's transitive axioms. No proof holes or native decision procedure are allowed.
