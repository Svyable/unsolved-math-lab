# The integer remainder in the outer difference budget

**Status: written proof with a core Lean candidate; actual-grid transport still required.**

The previous capacity bound for sixteen outer-grid cells with at least
eleven distinct differences and fiber sizes at most four was twenty
ordered collisions. The exact multiplicity constraints reduce that
upper bound to eighteen.

This excludes the three actual scalar-surviving profiles

- (13,4,4,4,1,3,11);
- (13,4,4,4,2,2,11);
- (13,4,4,4,3,1,11).

The argument does not require a particular split of the four midpoint
marks once the eleven single-middle-hit rows have been identified.

## Exact finite capacity lemma

Let s,d,t,q count difference values whose fibers have sizes 1,2,3,4.
If there are sixteen cells and at least eleven occupied difference values,

$$
s+2d+3t+4q=16,\qquad s+d+t+q\ge11.
$$

Subtracting gives

$$
d+2t+3q\le5.
$$

Therefore q is zero or one.

If q=0, then t≤2 and the ordered collision count is

$$
2d+6t=2(d+2t)+2t\le10+4=14.
$$

If q=1, then d+2t≤2 and t≤1, giving

$$
2d+6t+12=2(d+2t)+2t+12\le4+2+12=18.
$$

Thus the collision count is at most eighteen.

The abstract multiplicity inventory s=9,d=0,t=1,q=1 attains eighteen.
This is sharpness for the multiplicity constraints; it does not assert
that a four-by-four arithmetic difference grid realizes that inventory.

The requirement of eleven distinct values matters. With ten values,
s=8,d=t=0,q=2 has sixteen cells and twenty-four ordered collisions.

## Why the eleven-row profile fails

The eleven single-middle-hit rows have triples (u,v,z) with

- u in a four-mark left inventory;
- z in a four-mark right inventory;
- v in the four-mark middle inventory;
- u+z=2v;
- eleven distinct outer differences z-u, coming from distinct strides.

The ordinary midpoint tangent at q=2 gives at least

$$
4\cdot11-6\cdot4=20
$$

ordered equal-midpoint collisions.

The opposite-corner injection sends these collisions into repeated
differences on the same sixteen-cell outer grid. Each difference fiber
has at most four cells, and the selected rows supply at least eleven
distinct differences. The finite capacity lemma bounds the latter
collision inventory by eighteen. This is impossible.

## General source of the improvement

For k≥2 and a fiber of size n≤k, write e=n-1. Its ordered collision count is
e(e+1), and it consumes e excess occupancies beyond one per occupied
value. For a fixed total excess E, convexity concentrates excess into
full packets of size k-1 and one remainder. If

$$
E=(k-1)a+r,\qquad 0\le r<k-1,
$$

the resulting upper bound is

$$
k(k-1)a+r(r+1).
$$

Moving one unit from a smaller unfinished packet to a larger unfinished
packet increases the collision sum; iterating proves this packing bound.
The earlier linear estimate kE loses the remainder correction.
Here k=4 and E≤5, giving the full packet 3 plus remainder 2,
hence 12+6=18.

## Bridge and evidence ledger

| Step | Status |
| --- | --- |
| Four multiplicity counts imply collision capacity at most eighteen | Core Lean candidate in FiberRemainder.lean |
| Sharp multiplicity inventory and ten-value falsifier | Explicit core controls |
| Exact checker applies the capacity to the existing thirty-two profiles | Computational reduction to twenty-nine |
| Every actual outer grid yields those multiplicity counts | Written counting argument; Lean transport missing |
| Midpoint collision lower bound and opposite-corner injection | Existing generic bridge candidate |
| Complete actual-profile contradiction in Lean | Not yet assembled |
| Three separate c=10 saturation exclusions | Written arguments in SymmetricSaturation.md and SkewSaturation.md |

The counts have distinct meanings: the original split-energy checker
gives 51→32; this exact capacity refinement gives 32→29 at the scalar
level; the three independently reviewed saturation arguments would
leave twenty-six actual cases once all arithmetic bridges are supplied.
None of these counts establishes f₃(13)=13, and the new Lean sources
remain candidates until their named compilation and axiom audits pass.

## Written corollary: four marks in each band

Suppose all thirteen strides have right crossings and each of the three
bands has four marks. Let c be the single-middle-hit count, split as c₀+c₁,
and let i+j=4 be the middle-half sizes.

The two crossing capacities give 13≤4i+c₁ and 13≤4j+c₀.
Adding yields c≥10. The ordinary pooled midpoint estimate gives

$$
4c\le4(16-c)+24,
$$

hence c≤11 (the distinct outer differences also give c≤16).
Thus c is ten or eleven.

The refined collision budget above excludes c=11.
When c=10 there are three multiple-hit rows, so both middle halves are
nonempty. The split is 1+3, 2+2, or 3+1. The skew and symmetric saturation
arguments exclude all three.

This is a complete written combination of the stated crossing, energy,
and closure arguments. The corollary still needs its corresponding Lean
bridges and assembled proof. It does not address a lost right crossing
or the other band-size families.
