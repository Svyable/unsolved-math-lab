# Disjoint-owner realization — certified arithmetic barrier

2026-12-10. Follow-up to OWNERSHIP-PATH-RIGIDITY.md and PR #57.
Status: **kernel-certified finite construction; no improved Sidon bound,
no saturation construction, no full conjecture solution.**
Claim: this isolated burner on research/sidon-ownership-path-rigidity.
Previous branch receipt 2234ce364e15baadf8ce723f2ee2db602d3b1577.
Checked source commit e2d5a8b10bc435b05053ee6e1c9304af05e0f606.

## Scan / exact specification

Full target: Erdos30.erdos_30 in Svyable/formal-conjectures,
for every epsilon>0, h(N)-sqrt(N)=O(N^epsilon).
Current inverse upper-bound lane: PR #57, section 7, and
COMPARABLE-SCALE-OWNERSHIP.md at 4225d18. The earlier written
saturation argument forces a positive macroscopic overlap and
delocalization, while the two-step path fingerprint only controls
composable paths. PR #67 independently certifies the finite
per-label overlap matching interface; it is not a density obstruction.

Here we attack the remaining possibility: disjoint owner pairs.
The exact finite theorem is SidonDisjointOwners.realize_seams:
let L,R be nonnegative integer offset sets bounded by H, each
with distinct positive differences and with disjoint difference sets.
Let ds be any finite list without duplicate entries of positive
integers d<=H absent from the positive difference sets of both
L and R, with each d=a+r for a in L and r in R.
Then there exist K>=H, N>3K and a set B in [0,K] containing L
such that A=B union (N-R) has unique positive differences,
each requested seam gap d has a bulk owner p,p+d with p>H, and
p+a+N=(p+d)+(N-r). Distinct requested gaps have strictly
separated owner intervals, not just disjoint endpoints.
The standard ordered-positive-difference criterion for Sidon
is stated directly as DiffUnique; no Mathlib API translation
is claimed here.

For the original offsets in the source note, take R=1+R_original
and choose H to bound the offsets and seam sums. The modulus is
chosen by the construction, not fixed in advance. If R is positive
then A lies in [0,N-1]. Since L,R have disjoint internal differences,
the seam sums a+r are distinct: equal sums with different labels
would produce a common positive difference.

## Define / attack

Starting with a Sidon set C in [0,H] and an absent positive gap
d<=H, plant p=2H+1 and p+d. All old gaps are <=H and all
old-to-new differences exceed H. Two old-to-new differences
coincide only if their new endpoints agree and their old endpoints
agree, or if two old marks already differ by d. The planted gap
itself is new. Thus uniqueness survives, and no other previously
absent positive gap <=H becomes occupied. Iterate using the new
upper bound p+d. The induction certifies strict separation for
every pair of distinct requested gap owners, using uniqueness to
identify any other realization with its planted witness.

After planting, choose N=3K+1 and place the right endpoint set at
N-R. Its internal differences were preserved as absent in B.
Cross-block differences exceed K; their mutual uniqueness follows
from disjoint internal difference sets of B and R. This gives the
actual integer arithmetic relation in the ownership ledger,
not just a graph with formal labels.

The construction falsifies an unconditional assertion that
disjoint ownership of all escaped seam distances is arithmetically
impossible, even with the complete global positive-difference
uniqueness condition. It does not falsify any properly specified
near-extremal rigidity lemma. The upper bound K grows at most
exponentially in the number of planted gaps via the explicit
recurrence K_next=2K+1+d. The construction supplies only the
endpoint marks and two marks per requested gap. It supplies no
near-extremal size, near-complete difference occupation, or
uniform-window property.

## Certify

Lean 4.35.0-rc2, arm64-apple-darwin24.6.0,
compiler revision 11acb17ec6b07a8f9e9173e6845197929540936b.
Standalone file; exact command on connected Mac:

```sh
lean +leanprover/lean4:v4.35.0-rc2 -DwarningAsError=true DisjointOwnerRealization.lean
```

Exit 0. Initial run failed warning-as-error for an implicitly used
variable hH; renamed _hH, then strengthened the induction to
explicit interval separation and added the right-block bridge.
Final run output:

```
'SidonDisjointOwners.ordered_plant' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonDisjointOwners.plant_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonDisjointOwners.plant_no_other_short_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonDisjointOwners.plant_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonDisjointOwners.realize_gaps' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonDisjointOwners.ordered_join' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonDisjointOwners.join_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'SidonDisjointOwners.realize_seams' depends on axioms: [propext, Classical.choice, Quot.sound]
LEAN_EXIT=0
```

No sorry, admit, custom axioms, or dependencies on admitted parent
specs. SHA-256 b4548cd7c36b991db4dff1956309bc36b1b59a7924fe6110aa2c85636f614670.
Local Git blob b8a083a29b750e6c2d93efea3d976636d190d9d4 matches the
GitHub source blob at e2d5a8b10bc435b05053ee6e1c9304af05e0f606.
No full Lake build or independent kernel replay was performed.

## Exact integer replay

The following stdlib-only Python was executed in a separate local
container. It enumerates all nonempty Sidon subsets of the two
seven-element offset ranges, filters for disjoint internal
differences, plants every escaped seam gap, and checks the complete
difference inventory and all interval separations.

```python
from itertools import combinations

def diffs(A):
    return [b-a for a,b in combinations(sorted(A),2)]
def sidon(A):
    d=diffs(A)
    return len(d)==len(set(d))
def sets(U):
    for k in range(1,len(U)+1):
        for A in combinations(U,k):
            if sidon(A):
                yield A
def run(L,R):
    dl,dr=set(diffs(L)),set(diffs(R))
    if dl&dr:
        return None
    sums=[a+r for a in L for r in R]
    assert len(sums)==len(set(sums))
    ds=sorted(set(sums)-dl-dr)
    H=max((*L,*R,*ds,1))
    C=set(L)
    K=H
    pairs=[]
    for d in ds:
        p=2*K+1
        C.update((p,p+d))
        pairs.append((p,p+d))
        K=p+d
    N=3*K+1
    A=sorted(C|{N-r for r in R})
    assert sidon(A)
    assert all(pairs[i][1]<pairs[i+1][0] for i in range(len(pairs)-1))
    assert all(sum((b-a)==d for a,b in combinations(A,2))==1 for d in ds)
    assert all(p>H and q<N-max(R) for p,q in pairs)
    return ds,pairs,N,A

n=total=mx=0
for L in sets(tuple(range(7))):
    for R in sets(tuple(range(1,8))):
        z=run(L,R)
        if z is not None:
            n+=1
            total+=len(z[0])
            mx=max(mx,len(z[0]))
print('endpoint cases:',n,'planted owner pairs:',total,'max simultaneous:',mx)
print('example:',run((0,2),(1,4)))
```

Observed output:
```
endpoint cases: 1533 planted owner pairs: 4905 max simultaneous: 6
example: ([1, 4, 6], [(13, 14), (29, 33), (67, 73)], 220, [0, 2, 13, 14, 29, 33, 67, 73, 216, 219])
```

## Reduce / queue — density-conditioned realizability

The finite arithmetic-only prohibition is dead, not the
near-extremal attack. Do not extrapolate the sparse construction
to a saturator. Nor does this theorem exclude every local
configuration argument that uses forced density or occupation
to produce configurations.

The live target must quantify a genuine density/occupation cost:
for a sequence of ambient integer Sidon sets A_N in [0,N-1] with
the actual Umaru saturation hypotheses, prove the number of escaped
seam gaps realized in the deep bulk is o(sqrt(N)), or derive
a uniform positive normalized short-hole/window residual directly.
The exact finite countermodel forces the proof to use more than
the endpoint offsets, seam equations and Sidon uniqueness in
isolation. The current asymptotic inverse and ownership bridge
still require certification; no implication to the full target
has been kernel-certified. A promising subtarget is the minimum
ambient length or unavoidable occupation deficit for planting
a macroscopic set of escaped gaps while retaining |A|~sqrt(N).
The separated construction gives an existence upper bound only;
it does not give a lower bound on that minimum length.

No upstream statement edits, merges, external submission or
novelty claim.
