# Exact collision credits: a different finite stability attack

Source donor: PR #141 at 05502404a002a49c85d649883639327c628bd86d, MIT licensed. The earlier sharp coefficient
four argument uses a global small-denominator reciprocal budget and compensated
Bonferroni. Here define the credit of an unordered pair U in A by summing
2/r_A(m) over the actual common multiples m through N. Each m with r≥2 has
choose(r,2) pairs, hence spends exactly r-1 units. No independence, coprimality,
or global budget is needed for this conservation law.

Define E as the reciprocal product sum over pairs with product ≤ N. A new
sufficient LOCAL certificate is (N+1)/(ab) ≤ 2 credit({a,b}) for every conflict
pair. Summation gives (N+1)E ≤ 2S_N(A). The threshold graph has an isolated
largest vertex if min(A)*max(A)>N, and a dominating smallest vertex otherwise.
A recursive repair either retains the isolated vertex, deletes the dominating
vertex, or keeps it alone. The scalar threshold_vertex_step of SharpBridges
proves deletion mass squared ≤ 2E, with no global budget or analytic premise.
Composing gives (N+1) deletion mass squared ≤ 4 S_N(A).

The local certificate is automatic for positive pairwise-coprime families
with no triple intersections. It also permits triples: N=30, A={2,3,5}
has small reciprocal mass 31/30, outside the old budget, and credits
14/3, 8/3, 5/3 respectively. S=9, the local inequalities hold. This is
a new sufficient domain, not a claim the old domain is contained in it.
The local premise is not automatic: N=8,A={1,2,3} fails for pair {2,3}.
The earlier universal sharpness family remains applicable; this does not
settle exact minimizers or the original asymptotic value question (see
https://www.erdosproblems.com/783).

The Lean candidate uses the existing incidence, geometry, and scalar donors,
and builds its own pair credit and recursive energy proof. No parent kernel
status transfers. Global historical novelty is unestablished. Next target:
characterize all local failures, or replace pairwise feasibility by sparse
redistribution of credit while preserving the same actual multiplicities.
No merge or registry submission.
