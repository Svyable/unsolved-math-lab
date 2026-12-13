# One forbidden rectangle defeats a uniform first placement

Take a bipartite graph with N = 2^(d−1) labels on each side and delete exactly
A₀ × B₀, where |A₀| = |B₀| = s, 0 < s ≤ N/4. All maximum missing degrees
are just s.

Place the odd cube roles by a uniform random bijection to the A labels.
For any b in B₀, an even role can receive b exactly when all its d neighbors
avoid A₀. Thus all s labels in B₀ share the same available even roles.
Write Z for their number. Then Hall requires Z ≥ s, and

`E[Z] = N · choose(N−s,d) / choose(N,d) ≤ N · (1−s/N)^d.`

The middle identity is a uniform d-subset computation; comparing the
d factors gives the inequality, including the zero-numerator case.
Markov gives success probability at most (N/s)(1−s/N)^d.
For s = floor(εN) and 0 < ε ≤ 1/4 fixed, this tends to zero exponentially.

This is a failure of the uniform placement strategy, not a counterexample to
spanning embedding. There is a deterministic embedding: for d≥3 place A₀
among odd roles with first two coordinates 00 and B₀ among even roles with
first two coordinates 11. Each slab has N/4 roles, and two such roles can
never be adjacent. Extend both assignments arbitrarily to bijections.
All other host edges are present.

Together these statements show the need for correlations in the first
placement, even in a host where a simple correlated placement solves the
embedding exactly. Written proof, not a Lean claim. General forbidden
relations are not handled by the two-slab construction.
