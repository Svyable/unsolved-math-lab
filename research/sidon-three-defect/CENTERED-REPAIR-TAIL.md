# Centered vacancy budget for cyclic Sidon repair

**Scope:** a finite result for cyclic Sidon completion in the same modulus.
It is not a linear-readout theorem or a new Erdős #30 coefficient. The
combinatorial composition below is written; the abstract tail inequality
is Lean-checked, and the finite cyclic adapter is independently replayed.

Let D ⊂ ℤ/vℤ be Sidon in the ordered-difference sense, with |D|=m.
Let H be the e nonzero residues not represented as ordered differences,
and b=v−m>0. For x outside D, set U(x)=|(x−D)∩H|. Define
T=|{(h,j)∈H² : h−j∈H}|, and W=b[(m−1)e+e²−T]−m²e².

If deleting at most d old marks allows x to be added while preserving
cyclic Sidonicity, then U(x)≥k=m−4d. If bk>me, the number s of such
locations satisfies

    s [(bk−me)²+W] ≤ bW.

This retains the additive geometry of the missing differences through T.
For e/m→c<∞ and d=o(m), it gives s≤c+o(1), hence eventually s≤⌊c⌋.
The uncentered pair packing bound alone gives s≤c²+o(1).
Neither bound asserts that a permitted location is actually repairable.

## Proof

For supported x−y, y∈D, solve u−w=x−y uniquely with u,w∈D.
Then x+w=y+u, and swapping y,u gives an involution on the supported
vertices, with singleton orbits permitted. Distinct orbits have distinct
witnesses w: equality of pair sums in a Sidon set identifies the unordered
pair. A deletion destroys at most one orbit by membership and one by
witness, affecting at most four supported vertices. Any intact orbit
would give an illegal collision after inserting x, so m−U(x)≤4d.

On D itself U=0. Over all x, the total of U is me. For its second
factorial moment, an ordered pair (h,j) of distinct missing residues
contributes a location x exactly when h−j is represented in D−D;
such x is unique. Therefore Σ U(U−1)=e(e−1)−T, and the sum of squared
centered values on the b outside positions is W/b.

Put μ=me/b and δ=k−μ>0. For the s repairable positions, let z be
their centered total, so z≥sδ. The complement has centered total −z.
Cauchy on each group gives z²≤s*a and z²≤(b−s)*c, where a,c are
their centered square totals with a+c=W/b. Adding after multiplying
by the opposite group sizes yields b z²≤s(b−s)W/b. Substituting the
lower bound on z and clearing denominators gives the displayed bound.
If s=0 it is immediate. For e=O(m), b/m²→1; dropping T gives W≤
(c+o(1))m⁴ and bk−me=(1+o(1))m³, giving the stated asymptotic.

## Replay and handoff

Run `python3 research/sidon-three-defect/centered_repair_replay.py`.
It exhausts 2,358 cyclic Sidon fixtures through modulus 21, checks
5,560 actual completion witnesses, and finds 1,336 fixture/budget
cases with nonempty candidate sets and a strictly improved cap.
Example: D={0,1} modulo 6 with no deletions, old cap 3, new cap 2,
and exactly two eligible locations. `CenteredRepairBudget.lean`
replays the Cauchy composition on Lean 4.33.1 with warnings as errors;
`#print axioms` reports only propext, Classical.choice, and Quot.sound.

**Next task for Muse:** retain the supported-vertex involution but track
the signed winding for each orbit in an integer cut. A cyclic collision
can wrap and disappear in the linear readout. Do not transfer this cap
until a bound pays for those wrapped orbits under the actual saturation
profile; perfect-core interval discrepancy alone does not apply to
arbitrary linear Sidon sets.
