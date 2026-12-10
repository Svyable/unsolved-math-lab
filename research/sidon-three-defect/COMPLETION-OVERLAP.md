# Three-role overlap bound for Sidon completion

Let E and M be sets of integers whose nonzero signed difference sets are disjoint. This is exactly injectivity of (e,m) ↦ e+m on E × M, an obstruction that any disjoint Sidon completion must obey.

Fix distinct middle points x,y. A mixed conflict with one endpoint e and three distinct middle points x,y,z requires one of
```
e = x+y−z,    e = x+z−y,    e = y+z−x.
```
Within any one role, two distinct choices z,z' would manufacture the same nonzero signed difference in E and M (after reversing its sign if needed). So the pair belongs to at most three mixed conflicts of this type over **all** endpoint additions. This bound does not require E or M individually to be Sidon.

It is sharp even when both sets are individually Sidon and every endpoint lies outside the middle span. Take E={−8,−2,13}, M={0,1,4,9,11}; their positive difference lists are {6,15,21} and {1,2,3,4,5,7,8,9,10,11}, respectively. For x=0,y=9, the three third points are 11,1,4, with endpoint witnesses −2,−8,13. Only the three-middle-point conflicts are counted; the bound is not a bound on a *single* middle vertex's incidence, and does not settle the deletion budget or change the Erdős #30 constant.

## Verification

```sh
lean -DwarningAsError=true research/sidon-three-defect/CompletionOverlap.lean
```

Checked with Lean 4.35.0-rc2, exit zero, no Mathlib dependency. The first four results use only propext and Quot.sound; the concrete sharpness statement also uses Classical.choice. None depends on sorryAx. The example's separate within-set difference lists are given above for direct verification.
