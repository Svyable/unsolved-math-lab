# Arbitrary fresh Sidon insertion: exact repair

This extends the finite upper-insertion theorem from the parent branch. No
assumption that x is greater than the old set is used. A finite Sidon set A
is bounded by B, and x is not in A. Repetitions in unordered sums count.

Let W contain every normalized triple (a,b,c) in A with b<=c and x+a=b+c.
Let m(V)=|V|-nu(G(V)), where G(V) connects distinct triples sharing an
element, and nu is maximum matching cardinality. Let W_u be the triples
not containing u.

The attained minimum number of old elements deleted to insert x is:

* m(W) if there is no old pair summing to 2x;
* 1+min(m(W_u),m(W_v)) if u+v=2x, u<v, u,v in A.

The diagonal pair is unique by Sidon. All triple supports still have
incidence frequency at most two: equality of two triples sharing a
summand gives a Sidon equality; its alternative orientation would
force that summand to equal x, impossible by freshness. Matching does not
require acyclicity. Conditioning on one deleted diagonal endpoint removes
its covered triples; the residual triple-only problem has the same
degree bound. Competing lists can have repetitions or irrelevant old
elements; the final optimum is normalized to distinct actual old points.

Lean apex: Sidon340.Interior.exact_repair_optimum. The complete witness list
is constructed from the old bound B; B need not bound x. No assumption of
witness completeness, a matching oracle, or a diagonal existence oracle is
made. The theorem constructs the optimum and the matching extrema.

Replay: python3 verify.py (Lean 4.36.0). Existing proof audit extended to
Interior; Python brute-force repair checked against the formula over all
Sidon subsets of 0..9 and fresh candidates 0..11. CI evidence is required
at the exact head; no claim of passed verification until observed.

Prior art: parent branch (PR #147) supplied the degree-two cover/matching
theorem and upper-only repair. This is a complete new scope of that
mechanism, not a resolution of the greedy-growth conjecture or a
mathematical-priority claim. The earlier counterexample A={1,3,8,17}, x=10
shows why the extra pair must be accounted for. No Palomar submission.
