# The sharp clique partition/cover ratio on clique-star joins

**Partial resolution of the [Erdős–Faudree–Ordman ratio problem](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/CpOverCc.html).** Consider a complete core joined to a disjoint union of \(k\) nonempty complete leaf graphs, with a nonempty core. Leaf sizes need not agree. The sharp asymptotic coefficient of \(n^2\) in \(\operatorname{cp}(G)/\operatorname{cc}(G)\) over this full family is **\(1/56\)**. It is attained in the limit by [the four equal leaves with a \(3m\)-vertex core](CLIQUE-RATIO.md). For **all graphs with clique-cover number two** the sharp coefficient is **\(1/88\)**. No upper bound on the unrestricted optimum beyond the known general bounds is claimed.

## 1. A three-variable local dual

The cover number of a nontrivial clique-star is \(k\): the union of the core with each leaf gives a \(k\)-clique cover, and the edges from one core vertex to one vertex in each leaf require \(k\) distinct covering cliques. Normalize core size and leaf sizes by \(n\); call them \(b\) and \(a_i\), with \(b+\sum_i a_i=1\). It is enough to bound each subsequential limit with these limiting sizes fixed.

A mixed clique has \(u\ge1\) vertices in one leaf and \(v\ge1\) in the core. For a fractional upper bound allow only mixed patterns \(u+v\le8\). Enforce all cross-edge counts \(ba_i\) as equalities; enforce leaf-edge counts \(a_i^2/2\) and core-edge count \(b^2/2\) as upper capacities. The primal minimizes the normalized number of mixed cliques. In the dual, each leaf has a cross multiplier \(t_i\) and a leaf-edge multiplier \(l_i\); the common core multiplier is \(c\):
\[
t_i uv+l_i\binom u2+c\binom v2\le1,\qquad l_i,c\le0.
\]
The objective is \(\sum_i(t_i ba_i+l_i a_i^2/2)+cb^2/2\). The primal is feasible by single cross edges. We may add \(t_i\ge0\) to the dual without lowering the maximum: replacing a negative \(t_i\) by zero makes every constraint in that block have nonpositive left side and weakly raises the objective.

At a vertex of the joint feasible polyhedron, some leaf's active rows must have rank three in \((t_i,l_i,c)\); otherwise all \(k\) blocks together span rank at most \(2k\), less than \(2k+1\). Thus \(c\) comes from a vertex of the single-leaf polyhedron. There are 38 such vertices and 25 distinct values of \(c\). For any fixed such \(c\), each leaf section (in \((t,l)\)) can attain its maximum at a vertex. The polyhedra are pointed by the sign constraints, so the finite maxima can always be tested at vertices. The checker enumerates all intersections of the required numbers of independent active rows using exact rational arithmetic.

## 2. A simultaneous bound for every leaf-size vector

If \(b>0\), use \(r_i=a_i/b\) and \(q=k/56\); the target is
\[
 \frac c2+\sum_i(t_i r_i+l_i r_i^2/2)\le q(1+\sum_i r_i)^2.
\]
The case \(b=0\) has no positive limiting cross capacities, so is automatic. Let \(S_c\) be the vertex set of the single-leaf section. Choose rational \(\lambda\ge\max\{t:(t,0)\in S_c\}\) and put
\[
 M=\max\bigl(\{0\}\cup\{(t-\lambda)_+^2/(-2l):(t,l)\in S_c,\ l<0\}\bigr).
\]
Maximizing a one-variable concave quadratic shows \(t_i r_i+l_i r_i^2/2\le M+\lambda r_i\) for every \(r_i\ge0\). The difference between the desired sides is therefore at most
\[
 c/2+kM+\max_{s\ge0}\{\lambda s-q(1+s)^2\}.
\]
The last term is \(-q\) if \(\lambda\le2q\), otherwise \(\lambda^2/(4q)-\lambda\). The included replay verifies a nonpositive bound in all \(13\cdot25=325\) cases \(2\le k\le14\), trying \(\lambda\) on the grid \(0,1/12,\ldots,1\) and the exact lower endpoint. For \(k\ge15\) the general bound \(\operatorname{cp}(G)\le n^2/4\) suffices. \(k=1\) is just a complete graph.

## 3. Integral partitions and the exact two-cover case

To turn the limiting LP bound into integral partitions, discard all classes of limiting normalized size zero at cost \(o(n^2)\) single edges. Fix a clique size \(M_0\) and \(\eta>0\), scale the limiting mixed solution by \(1-\eta\), and realize its patterns fractionally, uniformly over copies in the appropriate leaf and core. For sufficiently large graphs all capacities with positive limiting masses fit. Assign remaining internal capacities uniformly to pure \(K_{M_0}\)'s; the total added normalized cost of these cliques is at most \(1/[M_0(M_0-1)]\). The remaining cross edges cost \(O(\eta)n^2+o(n^2)\) if assigned fractionally to single edges. The [weighted fixed-family rounding theorem of Rohatgi–Urschel–Wellens, Theorem 3.4](https://math.mit.edu/~urschel/publications/p2021d.pdf#page=11) transfers the fractional saving over single edges to an integral clique packing within \(o(n^2)\). Cover the unfilled edges singly, then let \(\eta\to0\) and \(M_0\to\infty\). This proves the upper bound for every convergent subsequence of the normalized sizes, hence the asymptotic upper bound.

If the cover number is two, deleting isolates leaves two cliques overlapping in the core (possibly empty). In normalized core and two leaf proportions \(x\), the dual objective is \(x^\mathsf THx/2\) where \(H\) has diagonal \((c,l_1,l_2)\) and off-diagonal entries \(H_{01}=t_1,H_{02}=t_2,H_{12}=0\). On each support \(J\) solve \(H_Jx=\gamma\mathbf 1,\ \sum x=1\) with \(x\ge0\). Singular bordered systems can be skipped: choose a maximizer of minimal support. Any nonzero bordered null direction has \(\sum d=0\), \(H_Jd=\delta\mathbf1\), and \(\delta=x^\mathsf TH_Jd=d^\mathsf TH_Jx=0\). It allows movement to the boundary without changing the objective, contradicting minimal support. Exact enumeration gives maximum \(\gamma=1/22\), hence maximum ratio coefficient \(\gamma/4=1/88\). The matching lower bound takes core \(5m\) and two leaves of \(3m\) each. Every clique scores at most one with edge score \(uv/2-u(u-1)/3-v(v-1)/4\); subtracting the score from 1 and multiplying by 12 gives \((u-3)(u-4)+3(v-u)(v-u-1)\ge0\) for integers. Summing the scores gives \((11m^2+13m)/4\).

Run `python3 clique_star_replay.py`. The exact rational computation and rounding argument are not Lean-checked or externally refereed. Proof developed in parallel and independently replayed. The important restriction is that different leaves do not overlap except via the common core; a general cover by cliques need not have this form. No matching Formal Conjectures PR was found by an all-state search for the authors; no priority claim.
