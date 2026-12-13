# Exact Sidon repair: shape, certificate, and remaining wall

## Theorem

Let A be a set of natural numbers satisfying the full Sidon condition:
a+b=c+d for old elements implies equality of the unordered pairs. Equal
summands are allowed. Let every old element be strictly below x. This also
makes A finite, including the empty-set case.

Write W_x for the distinct triples (a,b,c) in A^3 such that b<=c and x+a=b+c.
Join two different triples when their supports share an old element; call
this graph G_x. Let nu(G_x) be its largest matching size. Then

    min {|D| : D subset A and (A \ D) union {x} is Sidon}
        = |W_x| - nu(G_x).

Both extrema are attained. The graph G_x is a forest. A sound sublist of
more than 2t different witnesses already certifies that t deletions cannot
admit x; completeness is unnecessary for this lower bound.

Lean declarations: canonical_minimum_deletion, no_witness_cycle,
witness_count_le_twice_deletions, resistant_of_many_witnesses.

## Work backward from the optimum

The desired deletion set must hit every surviving collision. Above all old
points, the only nontrivial new equality is x+a=b+c: 2x exceeds every old
pair sum, and equalities with x once on each side cancel. Thus repairing
Sidon is exactly hitting the witness supports. This is
delete_insert_iff_hits, with no probabilistic or asymptotic hypothesis.

### 1. Order the three old points

Since x>c and x+a=b+c, one has a<b<=c<x. Each triple has one strictly
lower endpoint and one or two upper endpoints.

### 2. Prove ownership before counting

An old point can be the lower endpoint of at most one normalized witness:
two such equalities would give two different old unordered pairs of the
same sum.

An old point can also be an upper endpoint of at most one witness. If
x+a=u+c and x+a'=u+c', subtraction gives a+c'=a'+c. The Sidon alternatives
either identify the witnesses or force a=c, contrary to a<c.

Consequently, each old point belongs to at most two distinct witnesses.
Counting distinct witnesses is essential when b=c. The theorem does not
count that repeated endpoint twice.

### 3. Read the forest from the order

A shared point between different witnesses is lower in one and upper in
the other. Direct the edge from the smaller lower endpoint to the larger
one. Each vertex has at most one incoming edge, because its lower endpoint
can be upper in at most one other witness.

If a finite simple cycle existed, its vertex with largest lower endpoint
would have two incoming edges. This contradicts ownership. The formal
no_witness_cycle theorem excludes every n>=3 cycle of distinct witnesses
with all consecutive and closing edges.

The graph can branch. The explicit star in replay.py kills a path-only
argument.

### 4. Convert cover cost into matching savings

A matched pair of witnesses shares a deletable old element. Choose it,
then choose one old element for each unmatched witness. This costs at most
|W_x|-nu(G_x).

Conversely, assign each witness to one chosen deletion that hits it.
No deletion can receive more than two distinct witnesses. Every deletion
assigned two witnesses gives a disjoint pair, hence a matching. If q
deletions cover all r witnesses, this produces a matching of size at least
r-q. Therefore q>=r-nu(G_x).

This is the classical cover/matching mechanism under incidence frequency
at most two; the forest property is not required by this part of the proof.
Matching.lean proves the general finite statement. SidonMatching.lean
supplies its arithmetic premises, and Enumeration.lean constructs the
complete duplicate-free list from the intrinsic hypotheses.

The matching type partitions a duplicate-free witness list into singles
and adjacent disjoint pairs, allowing permutations. Thus the number k is
the ordinary matching cardinality, not a maximality surrogate.

## Exact two-candidate bridge

Let y=x+delta with delta>0. For a deletion set D, put B=A\D. Joint admission
of x and y is equivalent to four clauses:

1. D hits every witness x+a=b+c.
2. D hits every witness y+a=b+c.
3. Whenever x+a=y+b with a,b in A, a or b is deleted.
4. Whenever 2x=y+a with a in A, a is deleted.

These are delete_insert_pair_iff and one_delete_two_insert_iff. The cross
pair is unique when it exists, by cross_pair_unique. This is an exact
admissibility certificate, not an existence theorem for useful exchanges.

### Reflect the same arithmetic

For B below x, set R={x-a:a in B}. Its elements are positive, and R is Sidon.
The four clauses become absence, respectively, of the patterns

    d=e+f,    d=e+f+delta,    d=e+delta,    d=delta

among elements of R. At shift zero, admitting one candidate is precisely
sum-freeness of the reflected deficits. This is a proven transport:
insert_pair_iff_reflected_patterns. It exposes additive patterns on the
same old set, with all hypotheses recorded.

What does not cross this bridge is the incidence bound for one fixed
candidate. Different candidate colors can reuse an upper endpoint.
Therefore the forest and single-candidate matching formula cannot be
applied to the union.

## Falsifiers

| Proposed shortcut | Exact counterexample |
|---|---|
| Witness count equals deletion count | A={1,2,4,8,13}, x=14 has witnesses (1,2,13),(2,8,8). Deleting 2 repairs both. |
| Separate insertion tests suffice jointly | A={1,2}, x=4,y=5 passes separately; 4+2=5+1 obstructs the pair. |
| The diagonal condition can be omitted | A={1}, x=2,y=3 passes separately and has no cross pair; 2+2=3+1. |
| Copy r-nu to two candidate colors | A={1,5,7,8}, x=9,y=11 has five witnesses, maximum matching two, but optimum deletion cost two, not three. |
| Every component is a path | A={1,2,14,41,95,110,113,119,121}, x=122 gives a three-leaf star. |
| Drop the upper-candidate hypothesis | A={1,3,8,17}, x=10 has two triple witnesses and matching number one, but optimum deletion cost two because 10+10=3+17 is also possible. |
| Require distinct summands only | {1,2,3} has unique sums of distinct unordered pairs but 1+3=2+2. |

For the two-color falsifier, the complete witness list is

    (1,5,5), (5,7,7), (7,8,8), (1,5,7), (5,8,8).

Pair the first two and the third with the fourth to obtain a matching of
size two. Five vertices exclude a matching of size three. Deleting {5,7}
leaves {1,8,9,11}, which is Sidon; no single old deletion succeeds. The
complete list, matching cardinality, and actual repair are kernel-checked
in Examples.lean. No unproved transfer is used to certify this falsifier.

## Exact wall toward Erdős #340

The finite repair formula does not control the smallest successful
candidate along the original greedy construction. Deleting a previous
greedy choice changes that construction.

A useful next theorem must give a uniform estimate for collision
certificates across a specified interval along the *unchanged* greedy
history. A one-deletion/two-insertion certificate can help a separate
extremal augmentation problem only after proving existence of such a
certificate in the required window. The existence/window theorem and
any history-preserving transport are not supplied here. Concretely, a useful
greedy-window lemma must force W_x to be empty for some x in a quantitatively
controlled interval after an actual greedy prefix; a repair of that prefix
alone does not meet this requirement.

The upstream #340 target asks for at least a constant times N^(1/2-epsilon)
greedy elements up to N, for every positive epsilon and large N. This
package proves no improvement to that growth exponent, no positive
density of the greedy difference set, and no result about its containing
33.

## Verification and provenance

verify.py pins Lean 4.36.0, compiles from copied source in two fresh
directories with warnings as errors, audits every explicitly listed
public theorem, and runs the independent arithmetic replay both normally
and with Python optimization. The allowlist contains only propext,
Classical.choice and Quot.sound. Examples use kernel decide, not a native
decision oracle. The artifact manifest records the exact Git commit,
source SHA-256 hashes, theorem axiom sets, and test counts.

See provenance.json for the exact upstream definition snapshot. The
official general Sidon insertion characterization already exists there.
The generic cover/matching identity is classical, and related bounded-
frequency deletion arguments appear in prior Sidon research. This is a
certified finite mechanism and bridge implementation; mathematical
priority remains unestablished. No Palomar submission is authorized by
a successful build alone.
