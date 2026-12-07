# Non-clique cuts: the first two sizes are impossible

Let (G) satisfy WOWII #199's hypothesis (t(G) ≤ k+2), where (k=κ(G)) and (t(G)) is the largest order of an induced tree. If a set (S) violates the necessary Hamiltonian-path condition (c(G−S) ≤ |S|+1), then **|S| ≥ 2k+2**. Moreover, (S) must contain two nonadjacent vertices that do not attach to any common component of (G-S). This is not a resolution of the general conjecture.

## Pair rule and counting

Write (s=|S|), (m=c(G-S) ≥ s+2). For each (x ∈ S) let (R_x) be the set of components it neighbors and call that its row. Each row has size at most (k+1) by an induced star, while each component has at least (k) neighbors in (S) by vertex connectivity. Thus the incidence count satisfies (mk ≤ E ≤ s(k+1)), forcing (s ≥ 2k).

If (x,y) are adjacent or their rows meet, then (|R_x △ R_y| ≤ k). Use the edge (xy) as a backbone when adjacent. Otherwise use a shortest (x,y)-path through a shared component (shortest in that component together with (x,y)). Add a leaf from each component attached to just one endpoint. These leaves cannot meet each other or the internal backbone vertices, and the result is an induced tree. In the nonadjacent case the bound even improves to (k-1).

If every pair had symmetric difference at most (k), summing differences by columns of degree (d_j) would give
    k·s(s−1)/2 ≥ Σ_j d_j(s−d_j) ≥ k(ms−E) ≥ ks(s−k+1).
This would give (s ≤ 2k−3), contradicting (s ≥ 2k). So there are disjoint rows (A,C) whose vertices are not adjacent and whose symmetric difference exceeds (k).

## Excluding (s=2k) and (s=2k+1)

For (k=1), the hypothesis forbids an induced (P_4); connected (P_4)-free graphs are cographs, and the join theorem in the main note already gives a Hamiltonian path.

For (k ≥ 2), assume (s=2k+r) with (r=0) or (1). The incidence bound forces (m=s+2) and leaves at most (r) unused slots in the row capacity (s(k+1)). Thus every row has size (k+1), except possibly one small row of size (k). In particular (|A|+|C| ≥ 2k+1). Any other row meeting both (A) and (C) is impossible: its distances to the two disjoint rows sum to at least (|A|+|C|), but each distance would be at most (k) by the pair rule.

Put (O = [m] ∖ (A ∪ C)). If (|O| ≤ 1), no row can avoid both (A,C) because every row has size at least two. If (|O|=2), one of (A,C) is the unique small row, so again all other rows are too large to avoid both. The rows therefore separate into two nonempty sides: those meeting (A) and avoiding (C), and vice versa. Different-side rows can intersect only in (O). For (|O| ≤ 1) their distance is at least (2k-1>k). For (|O|=2) and (k ≥ 3), two full-size rows have distance at least (2k-2>k), and any cross pair containing the unique small row is disjoint by construction. Hence there is no adjacency and no shared component across the sides, contradicting connectedness.

The only leftover case is (k=2,s=5,|O|=2). Say (A) is the small row. There must be a compatible cross pair (B,D) (adjacent or sharing a component) for connectedness. The pair must consist of two full-size rows and have distance at most two, so both contain both columns of (O) and one column of (A) and (C), respectively. All seven columns have degree exactly two: the row sizes now sum to fourteen. The fifth row (F) cannot use either already full column of (O). The column of (A) not in (B) needs a second incidence, which can only come from (F). But (F) must then avoid (C) and cannot have size three using only (A), a contradiction.

## Audit and next step

The companion JavaScript exhausts (k=2,s ∈ {4,5}) at the incidence level. It checks 85 and 10,850 row multisets meeting the degree budgets, leaving 10 and 140 after the shared-component rule, respectively. Neither exhaustive case contains a connected allowed-pair graph. No Lean proof or claim of novelty.

Target: [DeLaViña–Pepper–Waller, Conjecture 3](https://www.uhd.edu/documents/academics/sciences/ind-radius-hamiltonian-pathsdec.pdf#page=29). For background on induced-tree bounds and connectivity, see [Erdős–Saks–Sós](https://www.renyi.hu/~p_erdos/1986-08.pdf). Next search starts at (s=2k+2); more slack appears in the row capacity, so do not assume the two-row partition persists.
