# Erdős–Faudree–Ordman clique partition / cover ratio

The [original problem](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CpOverCc.html) asks for the optimal coefficient of \(n^2\) in \(\operatorname{cp}(G)/\operatorname{cc}(G)\). The [1988 paper](https://www.renyi.hu/~p_erdos/1988-04.pdf) gave \(1/64\); [Ning's 2026 paper](https://arxiv.org/html/2609.20305v1#S1) still cites that construction and explicitly treats the *difference* as a different problem. Targeted searches, including an all-state GitHub PR query once the rate limit permitted it, found no matching Lean or upstream PR for the ratio problem.

**Lower bound \(1/56\).** Take \(G=K_{3m}\vee(4K_m)\), so \(n=7m\). There are four covering cliques (join each leaf cluster with the core); an edge from one core vertex into each of four leaf clusters requires four different covering cliques. Thus \(\operatorname{cc}(G)=4\).

Any clique has vertices in at most one leaf cluster. If it uses \(u\) leaf and \(v\) core vertices, score its cross edges positively, its leaf edges at weight \(-2\), and its core edges at weight \(-1\). The score is
\[
uv-2\binom u2-\binom v2
=1-\tfrac12 (u-1)(u-2)-\tfrac12(v-u)(v-u-1)\le1.
\]
Both subtracted products are nonnegative for integers. Summing scores across an edge partition yields
\[
\operatorname{cp}(G)\ \ge\ 12m^2-8\binom m2-\binom{3m}2=(7m^2+11m)/2.
\]
Dividing by \(4(7m)^2\) gives the stated lower bound. The two score lemmas in the companion Lean file were checked with warnings as errors on Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Both print only the three standard axioms; the graph construction and bookkeeping are written here, not fully formalized.

**Remaining optimization.** The universal partition upper bound \(n^2/4\) rules out cover numbers at least 15 for an extremizer beating \(1/56\). With cover budget \(r\le14\), encode vertices by their set of cover memberships; two distinct vertices are adjacent exactly when their types intersect. For each fixed clique-size cutoff \(L\), a fractional partition using cliques of size at most \(L\) can be symmetrized within each type. Its variables then index finitely many multiplicity vectors, with capacities \(x_i x_j\) for cross-type pairs and \(x_i^2/2\) within a type in the normalized limit. The weighted fixed-family packing theorem (see the weighted version discussed [here](https://math.mit.edu/~urschel/publications/p2021d.pdf#page=11)) rounds to an integral packing with error \(o(n^2)\); cover unfilled edges singly. In the other direction, replace each large clique of an optimal integral partition by the uniform fractional \(K_L\) decomposition of its edges. Its cost is \(\binom{m}{2}/\binom L2\), so the total extra cost is at most \(e(G)/\binom L2\). This supplies a convergent finite optimization route, not an evaluation of the exact global optimum. No historical priority claim.
