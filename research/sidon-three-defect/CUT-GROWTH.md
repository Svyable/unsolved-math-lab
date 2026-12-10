# Growth budget for a longest-gap Singer cut

## Exact target

Cut a perfect cyclic difference set D modulo odd v at its longest forward gap g. Use integer representatives in [0,v−1]. Delete k core marks, keeping at least two; insert r marks not originally in D, and assume the resulting readout is Sidon. Partition the circle by the retained core marks. Let b be the number of resulting arcs containing an insertion, k_active the number of deleted marks in those b arcs, and L the number of distances in [1,g−1] no longer represented by the retained core.

Then for r>0,

    r + b ≤ k_active + 1 + L.

In particular an intact longest-gap core admits **no insertion anywhere in the circumference**. More generally the net growth r−k_active costs at least r−k_active+b−1 lost prefix distances, with an extra charge for each additional used gap. This is a necessary bound for this cut and model, not for arbitrary Sidon sets.

## Proof

A perfect difference set realizes each nonzero ordered residue exactly once. The cut gap is unique: two distinct consecutive arcs of length g would realize the same residue. The span of the readout is v−g, so for d<g the unique pair that realizes d cyclically cannot be read as distance v−d. This recovers the known full short prefix of the cut (compare [Ma and Zhang](https://airr.science/papers/ARR-2026-0AM2DRPZJN92WSR1/versions/v1/)).

Take an arc between consecutive retained core marks that contains t≥1 inserted marks and j deleted marks. Its old length is at most (j+1)g, because it concatenates j+1 original gaps. If j≥1, uniqueness of the longest gap gives a strict bound. Hence at most j of the t+1 subdividing gaps can have length ≥g. If j=0, the arc has length ≤g and is split by at least one interior insertion into at least two positive lengths, so all subdividing gaps are shorter than g. In either case there are at least t+1−j short gaps in this arc.

Every subdividing gap in an arc with insertions touches an inserted mark. Summing the local bounds produces at least r+b−k_active short gaps; at most one of these crosses the cut. The remaining short gaps are new positive ordinary differences, distinct by the Sidon hypothesis, and none can already occur in the retained core. They therefore consume at most L positions of the original short prefix. This proves the bound. For zero deletions L=0 and r,b≥1 contradict it.

## Verification and handoff

```sh
lean -DwarningAsError=true research/sidon-three-defect/CutGrowth.lean
node research/sidon-three-defect/cut-growth.mjs
```

Lean 4.35.0-rc2 checked the short-orientation lemma and the two local gap-packing inequalities, only propext and Quot.sound. Circular dissection and global assembly above are written proofs, not yet kernel-checked. The replay accepts 104,672 successful small surgeries on five exact perfect cores, with 20,819 giving a positive lower bound and 5,215 attaining the local count; none is a no-deletion surgery. The general no-deletion statement is proved, not inferred from the search. Next: bound L by the geometry of the deleted marks and ask whether required endpoint growth can pay that bill. No new #30 constant or priority claim.
