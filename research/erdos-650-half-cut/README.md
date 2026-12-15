# Eleven and twelve matches in an open window

**Theorem.** For every natural \(m\le12\), \(f_3(m)=m\). Given \(A\subseteq\{1,\ldots,N\}\) of size \(m\) and any real \(x\ge1\), the open interval \((x,x+3N)\) contains distinct integers \(b_a\) with \(a\mid b_a\) for all \(a\in A\).

This is the three-length variant of [FC 650](https://github.com/google-deepmind/formal-conjectures/blob/89c8d112e9548c3509a3397cba0e047832052ebc/FormalConjectures/ErdosProblems/650.lean). The [van Doorn–Li–Tang result](https://arxiv.org/abs/2603.28636) concerns the original two-length problem. No historical priority claim. The Hall setup and floor transport adapt [Lab #112](https://github.com/Svyable/unsolved-math-lab/tree/4288a1ec49e6ca42aa753f5406b81325152a27ac/research/erdos-650-ten). This proof does not import its ten-point theorem or any SMT verdict from [#103](https://github.com/Svyable/unsolved-math-lab/pull/103). The arithmetic uses the interior cuts of [#111](https://github.com/Svyable/unsolved-math-lab/pull/111) directly.

## Why the midpoint matters

Set \(k=\lfloor x\rfloor\). Every integer strictly between \(k\) and \(k+3N\) is in the requested interval, including when \(x=k\). Apply Hall to an arbitrary subset of \(s\) strides. Partition its neighbor union after subtracting \(k\) into \(L=(0,N]\), \(M=(N,2N]\), \(R=(2N,3N)\) of sizes \(l,m,r\). Here \(m\) locally denotes the middle count.

The adjacent multiples crossing the first cut give \(s\le lm\) because their gap recovers the stride. Let \(T\) consist of the strides crossing the second cut inside the open interval. With \(t=|T|\), we have \(t\le mr\) and \(s\le t+1\). A loss forces stride \(N\) and both boundary marks \(N,2N\). In that case cut at \(N-1\) for the remaining strides. All are less than \(N\). The first column loses \(N\), the middle exchanges \(2N\) for \(N\), and \(t\le(l-1)m\).

For a stride in \(T\) let \(u,v\) and \(w,z\) be its two crossing pairs. If \(v<w\), then \(w-v\ge a\), with \(v=u+a\), \(z=w+a\). Hence \(2v\le3N<2w\). If \(v=w\), its outer pair \((u,z)\) has difference \(2a\).

Split the middle at \(3N/2\), counting equality in the lower half. Let the half sizes be \(i,j\), and let \(c\) count strides with \(v=w\). Each stride uses exactly two of three distinct-pair inventories. These are first crossings into the lower half, second crossings from the upper half, and outer pairs for the single middle hits. Thus
\[
  2t\le li+jr+c,\qquad t\le li+c,\qquad t\le jr+c,\qquad c\le lr .
\]
Together with the shifted cut these exclude every deficit \(l+m+r<s\le11\).

## Why twelve needs the opposite corners

Let \(b=|M\setminus\{2N\}|\). A single hit cannot be at \(2N\) because its first crossing would have stride \(N\) and the right neighbor would be excluded. Thus \(b\le m\), with \(b=m-1\) after a loss.

Count ordered pairs of different single-hit strides with equal middle mark. A mark used \(d\) times contributes \(d(d-1)\ge4d-6\). This gives at least \(4c-6b\) collisions. Now exchange the right coordinates of the two outer pairs. Equality of sums becomes equality of differences on \(L\times R\). This map is injective because exchanging back recovers both original pairs, whose differences identify the two strides.

A difference with multiplicity \(e>0\) contributes \(e(e-1)\le\min(l,r)(e-1)\). There are at least \(c\) distinct differences in the grid. Consequently
\[
  4c\le\min(l,r)(lr-c)+6b .
\]
The integer inequalities now exclude every deficient subset through twelve. Lean proves the scalar elimination and the full transport from divisibility. Injectivity gives the matching upper bound.

**Exact wall at thirteen.** The counts \((s,t,l,m,r,i,j,c,b)=(13,13,4,4,4,2,2,10,4)\) pass these inequalities. They describe a relaxed profile. No arithmetic counterexample follows. A next cut would have to couple the three multiple-hit rows to the unused differences of the same grid, or otherwise exclude all surviving profiles.

## Reproduction

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. From the repository root run

```sh
python3 -O research/erdos-650-half-cut/check.py
lean -DwarningAsError=true research/erdos-650-half-cut/HalfCut.lean
```

Set `LEAN_PATH` to the pinned libraries as in [the workflow](../../.github/workflows/erdos-650-half-cut.yml). It checks the head SHA, compiles in two fresh processes and inspects eleven HalfCut axiom reports and four SharpFour reports, including `Erdos650HalfCut.fScale_three_of_le_twelve`. The independent integer replay exercises strict endpoints, both kinds of maximum stride, equality at the midpoint, deletion of distinct differences, and the relaxed obstruction at thirteen. Computation is not a premise of the theorem.


## Thirteen-point cuts from sparse midpoint collisions

For a midpoint fiber of size d, the integer inequality 3d ≤ d² + 2 gives
2c ≤ C_mid + 2b after summation. The existing injection into opposite-corner
difference collisions in the SAME outer grid gives
C_mid ≤ C_diff ≤ min(l,r)(lr−c). Thus the new theorem is

    2c ≤ min(l,r)(lr−c) + 2b,

alongside the unchanged 4c bound. No additional geometric hypothesis is assumed.
The original opposite_corners API remains available; opposite_corners_two_bounds
exports both inequalities.

This removes exactly ten of the 51 previously surviving scalar profiles at
s=13, leaving 41. In the no-loss (l,m,r)=(3,6,3) profile, the double count forces
c≥8, but the new bound forces 5c≤39. The checker records the exact ten tuples
removed and retains (13,13,4,4,4,2,2,10) as a surviving relaxed model.

The three named scalar consequences are thirteen_three_six_three_no_loss,
thirteen_three_six_three_loss, and thirteen_four_six_two_loss. These do not
constitute a proof of fScale 3 13 = 13.

Falsifier when gap injectivity is deleted: let L={0,2,4,6}, R={20,22,24,26},
and use all sixteen outer pairs. Their actual midpoint set has seven elements;
the invalid generalized inequality would read 32≤14.

Parent provenance: the through-twelve source is commit
2b6d02a1108ce898a26bfc9c0df38b37adc6b898, checked by dedicated run 48981650054.
This extension requires its own exact-head workflow; the parent's receipt is
not inherited. Initial commit status: written proof and independent JavaScript
51→41 profile replay checked; new Lean elaboration pending its own workflow.

## Sharp bound on a four-by-four midpoint grid

The separate SharpFour.lean module proves the exact finite target:
four points on each outer side and at most four midpoint marks support
at most ten midpoint triples with pairwise distinct gaps. Ten is attained.
Its actual-fiber estimate bounds ordered difference collisions by eighteen
whenever the sixteen-cell grid has at least eleven occupied difference
fibers. Eleven selected triples would force twenty midpoint collisions,
and the same opposite-corner injection gives a contradiction.

See [SHARP_FOUR.md](SHARP_FOUR.md) for the complete statement, backward
proof, exact ten-row witness, twelve-row hypothesis-deletion control,
prior-art fingerprint and remaining Hall wall.

Applying this cap removes three more scalar profiles from the specified
41-row relaxation, leaving 38. The c=10 no-loss profile remains, with a
sharp geometric witness; actual multiple-hit and divisor closure are
still missing. This does not extend fScale_three_of_le_twelve to thirteen.

Current validation: both independent Python replays passed with
optimization enabled, including the exact 51→41→38 ledger and all sixteen
possible occupancy histograms in the critical sixteen-cell case.
The new SharpFour source awaits its own exact-head Lean/axiom receipt;
the parent status is not inherited. The workflow runs both modules twice
and requires fifteen exact named audits with only standard axioms.
