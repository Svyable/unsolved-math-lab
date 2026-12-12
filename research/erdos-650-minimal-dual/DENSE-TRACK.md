# Erdős #650: dense-track hole-pair injection

**WRITTEN unconditional finite theorem; new Lean source candidate, pending
exact-head CI.** No proof of f3(13)=13. No historical priority claim.

Source parent #151, commit 4ec9f12082b2a66ccd91c198be8f6ef7398510a0,
MinimalDual.lean blob 10ec723cfe778ee4e59d10350fc4eb77fec27e7f.
Import the actual marks, Nbr, Circuit and card_exact definitions.
Lean 4.35.0-rc2; Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
The parent gives actual minimal Hall circuits and real strict-window
transport. Prior #130 through-twelve proof is not imported as an axiom.

## The new method

Fix one actual integer window (k,k+3N), with positive strides S subset
{1,...,N}. Let G be the union of their complete sets of multiples.
Choose a stride a and define H = G \ marks(k,N,a).
This is an actual hole set, not a free geometric profile.

Partition S into ordinary strides b with a|2b, bad strides b<N
with a not dividing 2b, and the one possible extra stride N.

Every bad stride b has at least three consecutive multiples in the
strict window: its first strict multiple is <=k+b, so the third is
<=k+3b<k+3N. Two a-divisible points in any such triple would force
a|b or a|2b. Thus the triple supplies an ordered pair of holes
u<v with v-u=b or 2b.

If |H|<=3, bad b must satisfy N<=2b: otherwise its first six multiples
are strictly in the window (6b<3N). Two disjoint triples require
at least four distinct holes. Once N<=2b and b<N, each gap d
identifies at most one such b: the possibilities d and d/2 cannot
both lie in [N/2,N). Thus bad strides inject into actual hole pairs.

For any K with 2N<(K+1)a, ordinary strides inject into the positive
integer grid {1,...,K} by b -> 2b/a. Hence the exact finite capacity is

    |S| <= K + choose(|H|,2) + 1   (|H|<=3).

This uses arithmetic triple saturation, injective pair charging, and
complete support on the same window. No Hall minimality is needed
until the final adapter.

## New thirteen-row obstruction

If |G|<=12 and a is an actual stride, then 3N<=13a: otherwise thirteen
consecutive multiples lie strictly in the window. Thus 2N<9a and K=8
works. A row with >=9 marks leaves <=3 holes and forces |S|<=8+3+1=12.
Consequently every thirteen-row / at-most-twelve-mark obstruction
has every row of size at most eight. In particular N<=3a for every
stride: 9a<3N would produce nine actual marks.

The minimal-Hall circuit statement follows by the parent's card_exact,
which gives |G|=12 when |S|=13. The remaining frontier is actual circuits
of thirteen strides, every stride >=N/3 and every row <=8 marks.
The bound does not establish nonexistence of these circuits.

## Hypothesis ledger

* Actual divisibility and complete interval support: crossed via the
  literal parent's mem_marks, row_subset and new firstMark/initial_run.
* Hole count and half-stride gate: crossed by disjoint triples; false
  with four holes (a=3,b=2, triple blocks 2,4,6 and 8,10,12).
* Pair injection: crossed only with b<N and N<=2b. A gap 4 can encode
  both 2 and 4 without the half-stride restriction.
* Integer-grid cap: crossed under the explicit 2N<(K+1)a condition.
* Hall minimality/cardinality: parent card_exact, not a claim that
  every geometric track system is arithmetically realizable.
* Unconditional f3(13): owed; no checked exclusion of the surviving
  profiles or exact-LRA certificates is inherited.

## Replay

Normal and optimized Python executed independently of the Lean proof:
138771 actual windows (including 12000 seeded samples N=13..100),
8393 dense tracks, 17494 row checks, 2919 bad-pair injections, both
gap types, four-hole deletion, strict endpoint N=4,k=0,b=4.
The exhaustive range N<=11 is a local mechanism test, not a thirteen-case
certificate. The large samples are also not evidence of global UNSAT.

The workflow rebuilds the exact parent source and new module with warnings
fatal, checks all 31 named axiom receipts, no admission tokens or custom
axioms, then replays both Python modes. No local Lean executable available;
new Lean status is pending the dedicated exact-head gate.

## Next flip

Rerun the exact bounded-linear-track search with N<=3a and at most eight
hits for every row. Derive analogous restrictions for four/five holes
using shared-pair collisions rather than treating them as independent.
Bridge into the actual remaining unaligned/empty-cut cases in #153.
No merge, upstream or registry action.


## Strengthened theorem: four-hole saturation and secondary grid

The follow-up replaces the nine-hit gate with a seven-hit maximum:
every thirteen-stride, at-most-twelve-mark actual configuration has
each row of size at most 7, and every stride satisfies 3N<=8a.

Proof. The earlier three-hole theorem already gives N<=3a.
If row a has at least eight hits, H has at most four points.
There are two cases.

1. Some bad b<N/2. The first six b-multiples supply four distinct
   holes. Hence H is exhausted, all in that row and no later than its
   sixth multiple. If 8b<3N the seventh and eighth b-multiples both
   belong to row a, impossible because a does not divide 2b.
   Thus 3N<=8b. Every other bad c supplies a pair from H, both
   divisible by b, whose gap is c or 2c. Hence b divides 2c.
   The bad set injects into {1,...,5} via 2c/b since 2N<6b.
   Ordinary strides number at most six since N<=3a. Even including
   the separate possible endpoint gives 6+5+1=12.
2. Every bad stride is >=N/2, so bad strides inject into the
   at most six hole pairs. If N<3a, ordinary strides number at
   most five; adding the endpoint gives at most twelve. If N=3a,
   ordinary strides number at most six but a divides 2N, so the
   endpoint is already ordinary. Again at most twelve.

This excludes eight-hit rows. If 8a<3N the first eight strict
multiples are in the window, contradiction. The lemma transfers
unchanged to minimal Hall circuits using the parent's card_exact.

The strengthened Lean source is still a candidate pending a fresh
kernel receipt. It retains the original result as an intermediate lemma.
The exact four-hole replay executed normally and with -O: 138771
actual windows, 11662 dense tracks, 157 small-exception saturation
cases, 11505 all-large cases, and 212 secondary-grid transfers.
An actual positive control is k=4,N=5,S={2,3},a=3,b=2:
H={8,10,14,16}. With a=3,b=2 two disjoint triples can indeed
pay exactly four holes, so the three-hole hypothesis cannot simply be
weakened; saturation must be used instead.

**Updated remaining frontier:** actual thirteen-stride minimal Hall
circuits, strides >=3N/8 and no row with >=8 hits. The full f3(13)
theorem and checked exact-LRA exclusion are still owed. No claim of
historical priority or external submission.
