# The cut is part of the Sidon completion problem

## Exact all-cuts criterion

Let A be a set on the circle Z/v with v odd, represented by integer marks. A cut c reads the marks as the integers (a−c) mod v. For each unordered pair orient its unique shorter arc clockwise, writing it as (a,a+d] with 1 ≤ d ≤ (v−1)/2. The readout assigns that pair ordinary distance v−d if c lies in the arc and d otherwise. The half-open convention includes a cut immediately before the terminal mark, but not one immediately before the initial mark.

Pairs in distinct shorter-length classes cannot collide in ordinary length, since the two-element sets {d,v−d} are disjoint. Therefore:

- A class of size at least three forbids every cut.
- A singleton imposes no constraint.
- A doubleton with arcs I,J restricts the cut to I symmetric-difference J.

In particular the feasible cuts are exactly the intersection of all these symmetric differences, provided no class has size ≥3. One repeated class of short length d anchors every successful cut to at most 2d positions. The intersection can be computed by a sweep of arc boundaries; this is an exact obstruction, not a probability model.

**Pairwise feasibility fails.** At v=11 and A={0,1,2,4,7} every class has multiplicity two and all five cut constraints intersect pairwise. The d=1 class restricts a cut to {1,2}, the d=3 class forces 2 among those choices, and the d=5 class forces 1. No cut works. At v=5, A={0,1,2} is a positive control: cuts 1 and 2 both work. Thus checking class counts and compatibility two constraints at a time can miss a global obstruction.

## The dense Singer bridge: local deletion allowance

Fix a perfect cyclic difference set D and a cut c. Let B⊆D be the retained core and E be new marks outside D. Assume the linear readout of B∪E is Sidon. For w≤(v−1)/2 let S_w count positive ordinary distances ≤w from pairs involving at least one new mark. Let W_w count short arcs of D of length ≤w that wrap across c. In readout coordinates let L_w be the largest number of other marks of D at ordinary distance ≤w from any one mark of D. With k=|D\\B|, the necessary bound is

    S_w ≤ W_w + k L_w.

For every novel ordinary short distance d, the original perfect difference set has a unique shorter arc of length d. That arc must wrap at c or have a deleted endpoint; otherwise its retained ordinary distance duplicates the novel one. Each deleted endpoint removes at most L_w non-wrapping short arcs. The first term counts only the short arcs between the two width-w strips around the cut. This is a local bound: deleting even a point with large total conflict degree cannot reclaim more short differences than its local core neighbors. The argument uses no stochastic model and counts different novel distances only once.

**Next gate:** show that the required additions at an extremal Singer cut exceed this allowance at some w, or build a compatible example. This note supplies an exact filter and a small obstruction, not a new #30 upper bound, nor historical priority. Classical circular rulers are background; see [Tao's Sidon bound catalog](https://teorth.github.io/optimizationproblems/constants/5a.html).

## Replay

Run `node research/sidon-three-defect/cut-geometry.mjs`. Compared the all-cuts criterion against 199,268 direct integer Sidon checks and tested the local allowance in 29,046 cases based on the v=7 and v=13 perfect cores. The theorem and allowance are written proofs, not Lean-certified. The finite replay checks the derivation on fixtures, not the unrestricted asymptotic claim.
