# Closed three-block midpoint certificate

## Status and pinned replay

The checked component proves the right-closed three-block inventory from actual
divisibility witnesses, eliminates the nineteen-point scalar profiles, and
certifies an explicit surviving twenty-point relaxation.

- Source commit: `9b9951aeddf5c34a13b6113b556428bbe911d290`.
- Source path: `research/erdos-650-weighted-multicut/ClosedTriple.lean`.
- Source blob: `65f3b0f35bc12947cefce1cca5e10ffef429e204`.
- Source SHA-256: `99d34182e3ba859d43a7f8888c8c5bc2297c220b63b360f9d59fb84a5cc5633e`.
- Lean: 4.33.1, release, arm64-apple-darwin24.6.0, compiler commit
  `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Replay: `lean -o ClosedTriple.olean ClosedTriple.lean`, exit 0.
- Eight axiom receipts: seven use only `propext`, `Classical.choice`,
  and `Quot.sound`; `twenty_inventory_wall` uses no axioms.
- No `sorry`, `admit`, custom axiom, or `native_decide` is used.

The full four-block interval/Hall transport is a separate source component.
This receipt identifies exactly the inventory and scalar results checked here.

## Provenance

The opposite-corner energy argument and its finite-set machinery are retained
from Svyable/unsolved-math-lab PR130, pinned commit
`2b6d02a1108ce898a26bfc9c0df38b37adc6b898`, file
`research/erdos-650-half-cut/HalfCut.lean`, blob
`5f4dee6c42b5534333bb37adf72dca64be09fa50`.

The new application uses a right-closed three-block prefix inside an open
four-block interval. This permits the entire middle block in the energy
inventory. A shifted first cut removes the exceptional loss at the final
open endpoint. The donor argument is attributed; no claim of independent
discovery or literature priority is made by this receipt.

## Exact inventory theorem

Let S and G be finite subsets of the natural numbers, and let N,k be natural
numbers. Suppose every a in S satisfies 1 <= a <= N and every multiple b of a
with k < b <= k+3N belongs to G. Set

- L = {b in G : b <= k+N};
- M = {b in G : k+N < b <= k+2N};
- R = {b in G : k+2N < b <= k+3N}.

Write s=|S|, a=|L|, b=|M|, c=|R|. Then there exist natural numbers i,j,e such
that

```text
i+j = b
e <= a*c
2*s <= a*i+j*c+e
s <= a*i+e
s <= j*c+e
4*e <= min(a,c)*(a*c-e)+6*b.
```

This is `Erdos650ClosedTriple.closed_triple_inventory`.

For each stride q, the proof constructs consecutive multiples u,v across the
first cut and w,z across the second cut. Distinct strides give distinct pairs
because their coordinate difference is q. The collision set C consists of
strides with v=w; its outer pair satisfies z=u+2q.

Split the middle block at k+3N/2 into low and high parts of sizes i,j.
Every stride outside C occupies both relevant capacities, while a stride in C
occupies at least one. This gives the double-cover and two single-cover
inequalities. Repeated midpoints of the collision set inject into repeated
differences in opposite corners of L times R. The donor energy argument gives
the final inequality, with e=|C|. All these constructions appear in Lean.

## Nineteen: exact scalar elimination

The adjacent cut hypotheses

```text
19 <= a*b, 19 <= b*c, 18 <= c*d, a+b+c+d < 19
```

have exactly five solutions:

| a | b | c | d |
|---:|---:|---:|---:|
| 4 | 5 | 4 | 5 |
| 4 | 5 | 5 | 4 |
| 4 | 5 | 6 | 3 |
| 5 | 4 | 5 | 4 |
| 5 | 4 | 6 | 3 |

If the final cut loses stride N, then N is in S and N divides k. Move the first
cut from k+N to k+N-1 and use S without N. The left block loses k+N; the middle
block swaps k+2N for k+N and keeps its size. Consequently

```text
18 <= (a-1)*b.
```

Every listed profile contradicts this inequality. Thus the full final capacity
19 <= c*d is available under a nineteen-point deficiency, leaving the first,
second, and fourth profiles.

Apply the closed inventory to the first three blocks:

- Prefix (4,5,4): double cover forces e >= 18, contradicting e <= 16.
- Prefix (4,5,5): the energy budget forces e <= 13, while double cover gives
  e >= 13+i. Hence i=0,e=13, contradicting 19 <= 4*i+e.
- Prefix (5,4,5): double cover forces e >= 18, while energy gives e <= 16.

The source proves `nineteen_profiles`, `nineteen_no_loss`,
`nineteen_profile_impossible`, and transport adapters
`nineteen_shifted_impossible` and `nineteen_closed_impossible`.

## Deterministic falsification controls

`check19.py` uses explicit `require` guards, including under `python -O`.
The actual optimized Python replay exited 0. It checked:

- the exact five nineteen-point profiles;
- zero shifted-cut survivors;
- zero closed-inventory survivors;
- 190,331 actual-divisibility inventories for 0 <= N <= 10, every subset of
  {1,...,N}, and 0 <= k < min(lcm(1,...,N),96);
- 526 empty cases;
- 10,915 genuine exceptional endpoint cases with N in S and N dividing k;
- the twenty-point relaxation witness below.

The intentional negative control takes N=1,k=0,S={1}. The right-closed
three-block carrier {1,2,3} satisfies the inventory. Incorrectly replacing it
by the open carrier {1,2} gives e=1 and |L||R|=0, so the check must reject it.
This control was detected.

These finite controls test implementation and boundary handling. The Lean
theorems supply the unbounded proof.

## Exact next relaxation wall

The tuple

```text
(a,b,c,d,i,j,e) = (4,5,6,4,2,3,14)
```

has a+b+c+d=19<20 and satisfies all three full adjacent capacities and the
first closed-three-block inventory at s=20. It is certified by
`twenty_inventory_wall`.

This is a feasible abstract count profile, not an arithmetic counterexample.
The current scalar mechanism therefore stops precisely before twenty.

## Axiom receipts

```text
'Erdos650ClosedTriple.opposite_corners' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos650ClosedTriple.closed_triple_inventory' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos650ClosedTriple.nineteen_profiles' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos650ClosedTriple.nineteen_no_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos650ClosedTriple.nineteen_profile_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos650ClosedTriple.nineteen_shifted_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos650ClosedTriple.nineteen_closed_impossible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos650ClosedTriple.twenty_inventory_wall' does not depend on any axioms
```
