# Erdős 650: saturated half-grid obstruction

## Result and exact status

The new finite theorem is `Erdos650Saturated.actual_saturated_impossible`.
It concerns a complete divisibility neighborhood in the **open** interval
`(k, k+3N)`, written in relative integer coordinates as twelve ordered marks:
four in `(0,N]`, four in `(N,2N]`, and four in `(2N,3N)`. The two lower
middle marks are at most `3N/2`; the two upper middle marks are greater.

The first crossing grid `L × {m0,m1}` and the second crossing grid
`{m2,m3} × R` cannot both consist entirely of actual consecutive-multiple
pairs with stride at most `N`. Every successor-closure hypothesis and the
one required distinct-gap fact are derived from actual divisibility.
No Hall conclusion, analytic estimate, or external solver verdict is an
assumption of this finite theorem.

**Certification is partial in this session.** At source commit
`1914ea234a837f000e81b04fa9256610c2a58b06` (blob
`b89bc9cbe57110b454882a000a085d2bfca10976`), Lean 4.36.0 accepted all four
declarations and printed standard-only axiom reports. That invocation exited
1 solely because the unused parameter `h15` was reported under
warnings-as-errors. Commit `4aa58583cb8126e5f3faba659572ab37d229e860` changes
only that binder to `_h15`; proof bodies and statements are preserved.
The fresh strict replay of that corrected source hit the 180-second timeout,
exit 124, without compiler output. A minimal `import Init` smoke test also
timed out during the environment failure. **No current-head build-exit-0 or
remote-green claim is made.** The dedicated exact-head workflow remains the
verification gate.

The source has no proof holes or added logical axioms. The accepted reports
from the initial invocation were:

- `saturated_impossible`: `propext, Classical.choice, Quot.sound`.
- `actual_pair_closed`: `propext, Quot.sound`.
- `crossing_gap_ne`: `propext, Quot.sound`.
- `actual_saturated_impossible`: `propext, Classical.choice, Quot.sound`.

Parent: [twelve-point proof, lab #130](https://github.com/Svyable/unsolved-math-lab/pull/130),
exact commit `2b6d02a1108ce898a26bfc9c0df38b37adc6b898`.
Its existing theorem and files are unchanged. This draft does not prove
`f3(13)=13`, the unrestricted three-length problem, or a new result for the
already solved original two-length problem. Historical priority is not asserted.

## Ordered successor argument

Write the middle marks as `m0<m1<m2<m3`, the left marks as
`l0<l1<l2<l3`, and the right marks as `r0<r1<r2<r3`.
Let `qi=2m0-li`. Closure puts four strictly ordered reflections and the
larger mark `Q=2m1-l0` back in the twelve-mark neighborhood.

The four reflections force `q0≥r0>2N`. Together with
`m1-l0≤N`, this puts every `qi` strictly above `m1`.
There are now only six possible slots, and `Q>q0`.
The two upper crossing pairs at `r1` force
`3N≤2r1-m2`: if both successors stayed inside the interval, they would
exhaust the last two marks and repeat an actual crossing gap.

If `q0=r1`, ordered slot occupancy identifies all four reflections,
contradicting that upper inequality and `mi-l0<N`.
Thus `q0=r2` and `Q=r3`. A second upper closure forces
`3N≤2r2-m3`. The three remaining lower reflections occupy three of
`{m2,m3,r0,r1}`; each of the possible ordered placements contradicts one
of the two upper inequalities. The Lean proof retains these slot equalities;
it does not use the invalid shortcut of reversing an inequality between
unidentified slots.

## Stronger written formulation and exact integer budget

The separate candidate
`candidates/StrongClosure.lean` contains a stronger proof formulation,
the actual-divisibility adapter, and a finite fiber-budget lemma.
It has **not** completed a Lean check in this session and is not part of
the certified-declaration claim above.

The stronger written argument uses only successor closure of both full
grids and the lower extreme gap bound. Distinct upper gaps are unnecessary.
Put `t=2(m1-m0)>0` and `A={q3<q2<q1<q0}`.
Both `A` and `A+t` occupy the six marks
`{m2,m3,r0,r1,r2,r3}`. Also every `2a-a'`, for `a,a'∈A`,
is below `3N`.

If `q0=r1`, then `A={m2,m3,r0,r1}`.
The two upper reflections must be `r2=2r1-m3` and
`r3=2r1-m2`. The largest translated point is either `r2` or `r3`.
In the first case a further translate lies strictly between `r1,r2`.
In the second case two different translates lie strictly between
`r1,r3`, where only `r2` is available.

If `q0=r2`, then `q3∈{m2,m3}`.
Upper closure identifies `2q0-q3=r3`, while translation identifies
`q0+t=r3`. The translate `q1+t` lies strictly between `r2,r3`.
Both cases contradict the ordered neighborhood.

A second finite improvement concerns ordered collisions. If difference
fibers have size at most four and there are at most five excess cells,
their collision count is at most **18**, not the coarse upper bound 20.
The bound is sharp for fiber sizes `[4,3]`.
The candidate `FiberRemainder` proof makes the six residual capacities
`[0,2,6,12,14,18]` explicit and proves the list estimate by induction.

For the **symmetric** thirteen-row profile
`(l,m,r,i,j)=(4,4,4,2,2)`, both cuts have eight slots.
Failure of simultaneous saturation gives a total at most fifteen,
forcing at least eleven single-middle-hit rows. Eleven rows using four
middle marks require at least twenty ordered midpoint collisions.
The sixteen-cell outer grid with at least eleven distinct differences
has at most five excess cells and can supply at most eighteen collisions.
This is a written exclusion of that symmetric profile. Transport of the
counting data from the parent Finsets into this new formal core is still
required. Asymmetric `i,j=(1,3)` and `(3,1)` profiles are not excluded
by this particular adapter; other thirteen-row profiles also remain.

## Falsifier and controls

Counts and midpoint labels alone are insufficient. On
`L={0,1,2,5}`, `R={0,1,4,5}`, select the ten pairs whose sums lie in
`{1,2,5,6}`. They have ten different differences and only four sum labels.
This is an abstract finite countermodel to a midpoint-only bound of nine.
It is not an actual divisibility-window counterexample.

`check.py` passed **69,464 actual crossing controls** and **28 fiber
controls**, both with ordinary Python and with `python3 -O`.
It checks actual next-multiple closure, crossing injectivity, strict
endpoints, the midpoint-only falsifier, and the sharp eighteen-collision
budget. These enumerations are controls; they are not premises of a Lean proof.

## Replay and next implication

```sh
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true research/erdos-650-saturated/SaturatedHalfCuts.lean
python3 research/erdos-650-saturated/check.py
python3 -O research/erdos-650-saturated/check.py
```

The dedicated workflow repeats the primary Lean check in a fresh process
and audits exactly its four named declarations. Candidate compilation is
separate:

```sh
lean +leanprover/lean4:v4.36.0 -DwarningAsError=true research/erdos-650-saturated/candidates/StrongClosure.lean
```

The next formal bridge is from the actual Hall-subset neighborhood to the
ordered saturated grids and difference-fiber list, preserving the same
subset and both strict endpoints. Beyond that bridge, all remaining
thirteen-row profiles must still be excluded. No external submission,
registry action, or merge was made. AI-assisted.
