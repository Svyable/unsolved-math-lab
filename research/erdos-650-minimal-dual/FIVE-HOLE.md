# Five-hole rigidity: two arithmetic grids

**WRITTEN unconditional finite theorem; Lean candidate pending exact-head
kernel audit.** Parent DenseTrack.lean at ef8a25a7bc36ed7305bf71683ebbf39d05b8cddb
(blob dca9e9595e71500f6963c0050b7196922e8d0320); MinimalDual.lean unchanged.
The previous hosted run 48994740279 failed at lean-action setup because
the isolated Lake manifest did not exist. No proof compilation occurred.
This commit explicitly installs the pinned toolchain, runs lake update,
checks the Mathlib revision and then obtains the cache before compilation.
Local Lean remains unavailable. Do not inherit a successful proof status.

## Exact new restriction

With the actual complete strict (k,k+3N) union G of the positive
strides S subset [1,N], assume |G|<=12 and |S|>=13. The preceding
seven-hit result gives every stride >=3N/8 and every row at most
seven marks. If a has seven hits, it is the **only stride below N/2**.

The new finite theorem five_hole_small_capacity is stronger than this
adapter: assume 3N<=8c for every c in S, a in S with 2a<N,
H=G\marks(a) with |H|<=5, and some b<N/2 with b in S and a not
dividing 2b. Then |S|<=12. No Hall premise or exact cardinality
is needed in that theorem.

## Written proof

1. **Short-stride overlap.** For distinct a,b in [3N/8,N/2), a common
   gap d<3N/2 would be i*a=j*b with positive integers i,j<=3.
   Unequal such indices have ratio >=3/2, impossible since the stride
   ratio is <4/3. Equal indices force a=b. Thus every common gap is
   >=3N/2 and there is at most one common mark in each half of the
   actual strict window, hence at most two common marks.

2. A bad stride c (a not dividing 2c, c<N) below N/2 has at least six
   consecutive multiples. Each of two disjoint triples needs two
   holes, hence at least four holes in its row. Two distinct small bad
   strides would have >=3 common holes when |H|<=5, contradicting (1).
   Thus b is unique. All other bad strides are >=N/2.

3. F=H intersect marks(b) has >=4 marks. The bad strides separate
   into a secondary grid b|2c and an off-grid set b not dividing 2c.
   A bad off-grid row has a witness pair of holes (u,v), with
   v-u=c or 2c. Both holes cannot be in F. Each off-grid row is
   >=N/2 and <N, so the gap code identifies its stride uniquely.
   Therefore the number of off-grid rows plus choose(|F|,2) is
   <=choose(|H|,2). In particular the off-grid count is <=4.

4. Ordinary strides a|2c have integer quotient 2c/a in {2,3,4,5}
   because a<N/2 and every stride >=3N/8. They number at most 4.
   The possible bad endpoint N is separately charged once.

5. If 5b<=2N then 7b<3N and b has >=7 hits. Since a,b have at most
   two common marks, F has >=5 marks. Hence F=H, no off-grid row
   is possible, and the secondary grid has at most five strides
   (2N<6b). Thus |S|<=4+5+1=10.
   Otherwise 2N<5b. Every large secondary stride has 2c/b in {3,4};
   the unique small b itself accounts for at most one extra. The
   bad count is <=3+4=7, so |S|<=4+7+1=12.

6. In a hypothetical thirteen-row obstruction, seven hits of a
   imply 2a<N (the span is at least 6a). A distinct c<N/2 with
   3N<=8c must be bad: a|2c would force the quotient to be exactly
   2 and hence a=c. The five-hole capacity excludes it.

## Hypothesis ledger

- Actual divisibility and strict window membership: literal imported
  marks/mem_marks. Common-gap proof uses actual differences.
- Lower stride 3N/8: imported seven-hit theorem, **candidate** until
  the fresh exact-head build passes; the independent five-hole theorem
  takes it as a hypothesis.
- Primary/secondary grid counts: finite integer quotient injections.
- Pair budget: off-grid rows inject into actual hole pairs outside
  the saturated row's pair pool. No disjoint-endpoint assumption.
- Full thirteen theorem: still owed. In particular circuits with
  maximum row size <=6, and seven-hit circuits with just one short
  stride and all other strides >=N/2, have not been excluded.

## Independent replay

Normal and optimized Python runs both returned:
PASS 405980 windows; overlap pairs / saturation cases / thin / thick /
off-grid transfers: [6486, 5248, 5094, 154, 1].

The targeted enumeration deliberately exercises both branches, rather
than relying on random rare dense windows. A genuine thick fixture is
k=25,N=13,S={5,6}, a=6,b=5; the holes on the secondary row number five.
Deleting the lower-stride hypothesis gives k=11,N=9,a=3,b=4 with
three common marks 12,24,36. This falsifies the weakened overlap
lemma, not the conjecture.

The new FiveHole.lean source adds eleven named transitive axiom audits
and no admission tokens. The previous 31 audits must also pass.
No local Lean compiler receipt; exact-head CI is the verification gate.
No merge, upstream action, priority claim or full f3(13) claim.
