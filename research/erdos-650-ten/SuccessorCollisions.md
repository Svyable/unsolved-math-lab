# Difference uniqueness bounds successor collisions

## Exact finite theorem

For finite P,Q contained in a finite integer set M, let u,v be integers.
Assume
    p-u != q-v   for every p in P and q in Q.
Write U=(2P-u) union (2Q-v). Then
    2(|P|+|Q|) <= 2|U|+|M|.

SuccessorCollisions.lean formalizes this as successor_union_capacity. The
hypothesis concerns the original stride differences. Both P and Q may overlap.
No ordering, asymptotic, sieve, density or matching-existence premise is assumed.

## Proof

Let E={(p,q) in P x Q : 2p-u=2q-v}. Each coordinate projection of E is injective.
The two projection images are disjoint: if (p,z) and (z,q) both belong to E,
adding their defining equations gives p-u=q-v, violating the hypothesis.
Thus 2|E|<=|M|. The intersection (2P-u) cap (2Q-v) has cardinality |E|;
each affine image has the cardinality of its domain. Inclusion-exclusion gives
the stated inequality.

This connects uniqueness of differences to a bound on collisions of affine
successors. The finite lemma is reusable wherever its exact hypothesis crosses
a bridge; the target theorem does not inherit the source proof status.

The tight control is u=0,v=2,P={0},Q={1},M={0,1}. Removing difference uniqueness
fails at u=0,v=2,P={0,1},Q={1,2},M={0,1,2}: the proposed inequality becomes 8<=7.
The two controls are checked by the Lean kernel.

## Application to the next Hall profile: written transport

For a minimal eleven-stride Hall failure in an open 3N window, the new possible
profiles (|L|,|M|,|R|) are (2,6,2), (3,4,3), and (3,5,2). The ten-stride
profile is already handled by TenTransport.lean, subject to its audit.

Here is the complete mathematical elimination of (2,6,2). Let u<v be the left
marks. The first cut gives eleven actual pairs among twelve possible pairs.
For each row w in {u,v}, let P_w be the middle marks occurring in its actual
pairs. The differences z-w are distinct, because each actual pair is the
consecutive pair of multiples of its stride across the same cut. In particular
the cross-row difference hypothesis in the finite theorem holds.

Every doubled successor 2z-w lies in the Hall neighborhood unless it hits
the open right endpoint. When no successor is excluded, |P_u|+|P_v|=11
and |M|=6. The inequality gives |U|>=8. Every successor is strictly above
the least middle mark, so U together with u,v,min(M) gives eleven distinct
neighborhood marks, contradicting the deficient size ten.

If a successor is excluded, the bounds w<=k+N, z<=k+2N, z-w<=N force
w=k+N, z=k+2N. This must be the pair (v,T), T=max(M), with stride N.
The pair (u,T) would have stride greater than N, so it is the unique absent
first-cut pair. Delete the excluded (v,T) successor. Both remaining domains
are contained in M minus {T}, their total size is ten, and that ambient set
has five marks. The same inequality gives 2|U|>=15, hence |U|>=8.
Again u,v,min(M) supply three smaller distinct marks, a contradiction.

The cardinal consequences are formalized by eleven_two_left_capacity and
boundary_ten_capacity. The complete construction of these domains from an
actual deficient Hall set remains a written transport, not a completed
Lean theorem about that profile.

## Exact remaining wall

This file does not prove fScale 3 11 = 11. The two other eleven-stride profiles,
(3,4,3) and (3,5,2), remain, as does the Lean integration of the written
(2,6,2) argument into the actual Hall graph. The (3,5,2) profile saturates
the second-cut product after deleting stride N; it calls for a reverse
transport. The (3,4,3) profile has one missing first-cut pair.

The dedicated workflow audits this module and TenTransport.lean at the same
exact branch head. Candidate declarations become certified only when that
run succeeds. No historical novelty or registry claim is made.
