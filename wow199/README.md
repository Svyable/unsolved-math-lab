# WOWII 199: a sharp join case and a clique-cut obstruction

Let G be finite, simple, connected, and have at least two vertices. Write t(G) for its largest induced tree order, k for vertex connectivity (n−1 for K_n), and p(G) for the minimum number of disjoint nonempty paths partitioning V(G). WOWII #199 asserts that t(G) ≤ k+2 implies p(G)=1.

## 1. Sharp path-cover bound for a class containing all connected cographs

Suppose the components of the complement induce subgraphs F_1,...,F_r of G, where r≥2 and each F_i either is a singleton or is disconnected. This contains the connected cographs by their alternating union/join decomposition, and is strictly broader: for example, the join of a singleton with the disjoint union of P_4 and a singleton. Then

    p(G) ≤ max(1, t(G)−1−k).

Indeed, write S_i=n−|V(F_i)|. All cross edges between factors are present. The exact join path-cover formula is

    p(G)=max(1, max_i (p(F_i)−S_i)).

For the lower bound, restricting a path partition of G to F_i can increase its number of paths by at most S_i. For the upper bound, start from minimum partitions of the factors and view each path as a block colored by its factor. If no color has more blocks than all other colors combined plus one, arrange blocks without equal consecutive colors and join them at their endpoints. The color condition suffices by induction: remove one token from each of two most numerous distinct colors, then prepend those two in whichever order avoids the first remaining color. After removal the condition still holds, since either the largest remaining count has decreased or it came from a third tied color, in which case the original total is at least three times that count. Cases of at most two tokens are immediate. If there is a dominant factor with L blocks, split outside paths until the number of outside blocks reaches L−1, or all outside vertices are singletons. Alternate the two sides, separating as many pairs of dominant blocks as possible; this yields at most max(1,L−S_i) paths. Connections are all cross edges; the other factors can occur in any order.

The path cover of any nonempty F_i has size at most its independence number: one chosen endpoint from each path of a minimum partition is independent, since an edge between endpoints of two paths would allow merging. Any independent set of F_i forms the leaves of an induced star with a vertex from another factor. Thus p(F_i) ≤ t(G)−1. Finally, k=min_i S_i. If a largest factor is nonsingleton, deleting its complement realizes this upper bound because that factor is disconnected, and any smaller deletion leaves vertices in at least two factors, hence a connected graph. If all factors are singletons, G is complete and the convention gives the same equality.

In particular, WOWII #199 holds on this class. The bound is tight: K_k joined to an independent set of m≥2 vertices has connectivity k, induced tree number m+1 (a star, or at most a single edge if it includes two clique vertices), and path cover max(1,m−k). Taking m=k+2 shows that the proposed hypothesis cannot be weakened to t(G)≤k+3 even for cographs. This is a counterexample to the relaxation, not to the original.

## 2. No clique-cut certificate against the original conjecture

For any graph satisfying the original hypothesis, every nonempty clique S obeys

    c(G−S) ≤ |S|+1.

This is necessary for a Hamiltonian path, but not sufficient in general. Proof: let s=|S|, and suppose m=c(G−S)≥s+2. For a component C_i let D_i⊆S be its attachment set, and d_i=|D_i|≥k: deleting D_i separates C_i from another component. Put E=∑_i d_i. Each x∈S has neighbors in at most k+1 components, because picking one neighbor from each gives an induced star at x and t(G)≤k+2. Hence mk≤E≤s(k+1), so s≥2k.

For any pair x,y in S, take edge xy as the middle of a double star and choose one leaf from each component attached to exactly one of x,y. Leaves from different components are pairwise nonadjacent. Thus each pair is separated by at most k of the D_i, since t(G)≤k+2. Double-count separated pairs:

    k·s(s−1)/2 ≥ ∑_i d_i(s−d_i)
                  ≥ k(ms−E)
                  ≥ k·s(s−k+1).

The middle inequality uses d_i≥k and s−d_i≥0. As k,s>0, it yields s≤2k−3, contradicting s≥2k. Therefore a counterexample cannot be certified by a clique violating the component-count condition. For split graphs it passes the component-count condition for every nonempty cut: from any cut remove its independent-side vertices from the cut, adding those vertices back to the graph. Each either joins the one surviving clique component or is isolated, so the component count cannot decrease, and the cut only shrinks. If the clique-side cut was empty, the graph obtained is connected. This does not show all split graphs are traceable.

## Status, provenance, and replay

- Exact target: [DeLaViña's catalog, #199](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=118), also [DeLaViña–Pepper–Waller, Conjecture 3](https://www.uhd.edu/documents/academics/sciences/ind-radius-hamiltonian-pathsdec.pdf#page=29). [Formal Conjectures #8949](https://github.com/google-deepmind/formal-conjectures/pull/8949) covers connectivity at most one; it does not resolve the general problem.
- [Lin–Olariu–Pruesse](https://digitalcommons.odu.edu/computerscience_fac_pubs/118/) studied exact path covers and traceability on cographs. We use the join recurrence, not a new algorithm for cographs. The material here is the sharp induced-tree/connectivity bound and separate clique-cut argument. No priority claim; general #199 remains open. Neither proof is Lean-formalized.
- Run `python3 replay.py /path/to/nauty/geng`. It checks the claimed inequalities with graph6 inputs, induced-tree and separator enumeration, and independent endpoint-subset and partition dynamic programming for exact path covers. On 12,112 connected unlabeled graphs of orders 2–8: 545 satisfy the join-class conditions; 65,005 clique cuts were examined, including 1,571 with at least two more components than cut vertices. Also checked 30 examples of the sharp family.
- Next: focus on non-clique cuts, or find a split obstruction that satisfies all component-count inequalities; do not repeat searches based on simple clique-cut excess.
