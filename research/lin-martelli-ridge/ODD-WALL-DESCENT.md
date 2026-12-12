# Odd descent rules out regular degree-twelve wall coorientation

## Pinned goal and outcome

For the genuine 128-chamber hyperbolic manifold X in [Lin–Martelli §2.2](https://arxiv.org/html/2610.15698v1#S2.SS2), the degree problem asks for a connected finite cover making every lift of every Coxeter wall two-sided. Previously: degrees not divisible by four and degree four are excluded; an explicit regular degree-16 cover exists. Thus the minimum lies in {8,12,16}. The next gate is to eliminate degree 12, either by forcing a degree-four factor or excluding the remaining monodromies directly.

**Result:** no regular degree-12 cover works. More generally, no degree-12 cover whose monodromy preserves a partition into four blocks of size three works. Among regular covers the minimum is now 8 or 16. The unrestricted minimum is still 8, 12, or 16.

## Lemma: coorientation descends through odd fiber sizes

Let Z → Y be a finite cover of odd degree and let S be an embedded connected codimension-one wall in Y. If S is one-sided, choose a loop g in S that reverses its local normal orientation. The permutation of the odd-sized fiber over the basepoint induced by g has an odd-length cycle (its cycle lengths sum to an odd number). If the length is m, then g^m lifts to a closed loop on the component of the inverse image of S containing the chosen sheet. Its normal orientation is still reversed: the lifted normal line is the pullback of the downstairs normal line, and m is odd. Thus at least one component upstairs is one-sided. Contrapositively, if all components upstairs are two-sided, S was already two-sided downstairs. The proof does not require normality or a connected inverse image of S.

It follows that if Z → X is coorienting and factors as Z → Y → X with upper degree odd, then Y → X is coorienting. Apply the preceding lemma separately to each connected lifted wall in Y.

## Degree-twelve application

A connected degree-12 cover with a monodromy-invariant block system of four blocks of size three factors through a degree-four cover: the action on the blocks is the intermediate cover, and the index of the sheet stabilizer in the block stabilizer is three. Odd descent would make the intermediate cover coorienting, contrary to [the four-sheet obstruction](FOUR-SHEET-COORIENTATION.md).

If Z → X is regular of degree 12, its deck group has order 12 and hence has a subgroup of order three by Cauchy's theorem. Quotient Z by that freely acting subgroup. This gives an intermediate degree-four cover, whether or not the subgroup is normal. Thus all regular degree-12 covers are excluded. More generally, every regular cover with a deck subgroup of odd order and index four is excluded. In particular, a solvable deck group with exactly two powers of two dividing its order cannot work, by existence of Hall subgroups in finite solvable groups. This last corollary is not needed for degree twelve.

**Remaining gate:** a degree-12 candidate must be irregular and lack a four-by-three block system. Even-sized fibers cannot be removed by this argument: the orientation double cover of a one-sided wall kills its normal orientation character, and the abstract two-sheet transposition has no odd cycle. No statement about symplecticity follows.

## Verification and scope

```sh
lean -DwarningAsError=true research/lin-martelli-ridge/OddWallDescent.lean
node research/lin-martelli-ridge/four-sheet-coorientation.mjs
```

Lean 4.35.0-rc2 checked the three-sheet finite permutation lemma and the resulting absence of a reversing permutation under its two fixed-point exclusions. Both audits use only propext, Classical.choice and Quot.sound. The covering-space argument, arbitrary odd-degree lemma, and degree-twelve corollary are written proofs, not Lean theorems. Independently reran the four-sheet finite certificate on the exact fixture: 19 vertices, 36 edges, 106 backtracking nodes, 19 positive delete-one controls. No external referee or priority claim.
