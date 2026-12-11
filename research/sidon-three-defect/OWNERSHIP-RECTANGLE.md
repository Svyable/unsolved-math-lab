# Cross-distance rectangles: disjoint-owner rigidity

Status: kernel-checked finite supporting reduction, not a new Erdős #30 bound.
Parent: PR #67, 13c3ad2faf85ccd9cb1279f511b857efab558744.
Research branch: research/sidon-owned-overlap-matching-dec10.

## Scan, spec, and concentrate

PR #57's multiscale ownership-rigidity gate remains open. The sibling
research/sidon-ownership-path-rigidity at 2234ce364e15 certifies a two-step
path fingerprint but explicitly notes that disjoint matchings evade paths.
This follow-on targets those matchings, and also selected matchings inside
a branching graph. The exact canonical target remains Erdos30.erdos_30;
breaking the smoothing coefficient does not establish its two-sided exponent.

## Definitions and certified claims

For L, R, B lists of left, right and bulk marks, Seam(N,d) means d+b=N+a
for some endpoint labels a,b. Edge is an unordered pair of distinct bulk
marks realizing a seam length. forward_edge_iff connects it to the actual
overlapTriples enumeration in the imported PR #67 file.

OutsideGap(d) means d is already realized by a positive difference with
at least one nonbulk mark. Mask(d) is OutsideGap(d) or Seam(d).
Available(H) consists of positive distances <= H outside Mask.
Extra(H,partner) consists of realized seam distances <= H whose ordered
owner pair is not selected by the supplied partner function. Only mutual
partner equalities on selected edges are required; no global involution
assumption is hidden.

For two separated selected edges x<y<u<v, the four cross slots are
t,t+d1,t+d2,t+d1+d2. For arbitrary ordered lower endpoints x<u, including
interleaving, the absolute-gap pattern is
[s,s+d2,|s-d1|,|s+d2-d1|], s=u-x.

Certified:
- forward_edge_iff, bulk_avoids_outside: connect the graph to the enumerator
  and exclude a previously owned nonbulk difference.
- cross_seam_forces_branch: a cross seam forces an actual second neighbor,
  even if it was previously classified as an unowned demand.
- rectangle_mask and rectangle_slot_injective: separated pair.
- all_slot_injective and all_slot_avoids_mask: all relative orientations.
- rectangle_budget: 4 * P <= length(Available(H)) for any nodup list of
  valid pairs contained in width H, under the full matching premise.
- selected_slot_injective, selected_slot_in_union, selected_rectangle_budget:
  4 * P <= length(Available(H)) + length(Extra(H,partner)), for arbitrary
  ownership graphs and any nodup list of valid selected pairs.
- pattern_slots, mask_cover_excludes_pair, separation_mask_cover:
  a cover of every feasible shift by zero or Mask rules out the pair;
  a cover of the separated shifts rules out separation. These are
  conditional exclusion theorems, not existence claims for such covers.

All 15 printed new theorem axiom audits use only propext, Quot.sound and
where needed Classical.choice; two have no axioms. No admitted theorem.
The imported base is rebuilt from exact PR #67 source and audited.

## Replay / falsification

ownership-rectangle-replay.py uses only Python stdlib and exact integer
arithmetic. Exhaustive scope: 2 <= N <= 32, A contains 0 and N-1, |A|>=6;
all ordered contiguous L/B/R partitions with nonempty ends and |B|>=4;
all selected matchings with at least two edges. 19,552 sets, 22,984
partitions, 358 graphs with >=2 edges, 134 selected matchings (all pure),
134 rectangles (132 separated, 2 nonseparated), 268 span budget checks,
14 tight budgets, 4 nontrivial separation-translation tests with 2 zero
candidate results. No counterexample in this scope. The full histogram and
witnesses are in ownership-rectangle-replay.json.

Concrete pure matching witness: N=31, A=[0,4,9,10,12,23,30],
L=[0], R=[23,30], B=[4,9,10,12], owner edges (4,12),(9,10).
At H=10 the lengths 8,1 fit a separated interval arithmetically (t=1),
but Mask contains 1,4,7,8,9,10. No separated placement is allowed.
The actual nested pair uses 2,3,5,6. This shows structure beyond the
cardinality 4 <= 4, not nonexistence of the pair.

Independent explicit branching fixture beyond exhaustive range:
N=300, A=[0,100,101,106,125,281,295,299], L=[0], R=[281,295,299].
B=[100,101,106,125] has ownership path lengths 1,5,19. Select the
first and last edges: the cross gap 5 is an additional seam edge.
This validates the need to allow extra seam slots in the injection
classification; it does NOT show a violation of the scalar budget
without its correction (none observed in the exhaustive scope).

## Certify

In research/sidon-three-defect:
    tmp=$(mktemp -d)
    lean +leanprover/lean4:v4.35.0-rc2 -DwarningAsError=true -o "$tmp/OwnedOverlapMatching.olean" OwnedOverlapMatching.lean
    LEAN_PATH="$tmp" lean +leanprover/lean4:v4.35.0-rc2 -DwarningAsError=true OwnershipRectangle.lean
    python3 ownership-rectangle-replay.py --max-n 32
Initial checks failed for unknown Bool simp names, unused binder and
incorrect list-length refolding, redundant dsimp, and unavailable
by_contra tactic in the prelude. Repaired these without changing
conclusions. Final warning-as-error checks and exact replay passed.
No full Lake build: standalone prelude proof files, local olean
compiled in isolation. No independent verifier or new mathematical
priority claim; no registry submission.

## Reduce / next frontier

The scalar budget alone can be slack: the cross slots are actual
bulk differences, so their availability is necessary but not enough
to exclude a macroscopic matching. The structural obstruction is
the translation mask, not the raw number of slots.

The next missing lemma is a uniform mask-cover/packing theorem for
forced endpoint geometry and short-distance occupation, including
interleaved placements and the branching correction. Need show either
that sufficiently many forced seam demands cannot be realized
simultaneously, or that realizing them forces extra seams / forbidden
configurations with a positive normalized hole/variance penalty.
Need concrete saturation hypotheses, Hall/packing or additive
structure stronger than per-pair cover, and a conversion to the
HZ defect budget. These are OPEN; no full conjecture reduction,
new coefficient, or asymptotic result claimed.
