# An attachment-budget theorem for induced trees and vertex cuts

**Two consequences.** Write k=κ(G) and b=t(G)−1, where t is the maximum induced-tree order, and let S be a vertex cut in a finite connected simple graph. For all such graphs:

1. If s=|S|=2k, then c(G−S)≤2t(G)−3. More generally, in the range 2k≤s<2k+k(b+1)/(2b), the elementary incidence bound k·c(G−S)≤sb is always strict.
2. Under the WOWII #199 hypothesis t(G)≤k+2, any cut with c(G−S)>|S|+1 must have |S|≥2k+floor((k+1)/2)+1. This replaces the previous barrier of about 7k/3 with about 5k/2. It does not settle #199.

## General reduction

Take s=|S| and m=c(G−S)≥2. Make a binary matrix whose rows are vertices of S and whose columns are components of G−S. An entry records whether the vertex has a neighbor in that component. For any b≥t(G)−1, row degrees are at most b, by the induced-star argument. Column degrees are at least k, since deleting all S-neighbors of a component separates it from another component. Write E for the sum of the entries, δ=sb−E for the row deficit, and e=E−mk for the column surplus.

The **attachment graph** on the rows joins vertices adjacent in G or having a common column. If deleting rows disconnects this graph with two nonempty sides, the same vertices disconnect G: a component of G−S cannot attach to both sides, and no direct edge can cross. Moreover, by the [induced-backbone argument](NONCLIQUE-CUTS.md), every attachment edge has Hamming distance at most b−1, and at most b−2 if it is not an edge of G. Consequently the graph of pairs at distance at most b−1 is k-connected whenever it has at least k+1 rows. This is a necessary, computable filter on candidate matrices, not a graph reconstruction theorem.

Consider the h=s−w full rows (degree b), where w is the count of short rows. In column j write full-row degree as d_j=k−a_j+e_j, with a_j counting short-row incidences and e_j the nonnegative surplus of that column. Then a_j≤w, Σa_j=B=wb−δ, and Σe_j=e. The number of row pairs separated by columns, counted with multiplicity on full rows, obeys

    Σ_j d_j(h−d_j)
    ≥ m k(h−k) + (2k−h−w)B + (h−2k−e)e.

Indeed expand the product, use Σa_j²≤wB, Σe_j²≤e², and discard the nonnegative term 2Σa_j e_j. If the lower bound exceeds (b−1) times the number of full-row pairs, then some pair of full rows has distance greater than b−1. This pair must be disjoint, as otherwise it is an attachment edge.

Given disjoint full rows A,C, there are exactly m−2b outside columns. Every full row meets exactly one of A,C: it cannot meet both, since its two distances would sum to at least 2b>2(b−1), and it cannot miss both if m−2b<b. Two full rows on opposite sides intersect only in the outside columns, so their distance is at least 2b−2(m−2b). If this exceeds b−1, deleting the w short rows separates A from C and forces w≥k. **Deleting the short rows rather than bounding their distances is the key gain.**

## Universal strictness at the incidence ceiling

Suppose mk=sb, so every row is full and every column has degree k. The Hamming sum is m k(s−k)=sb(s−k). For s≥2k it exceeds (b−1)s(s−1)/2: after canceling s and rearranging, the strict inequality is (b+1)s>2bk−b+1. Thus two rows are disjoint. If s<2k+k(b+1)/(2b), then m−2b<(b+1)/2, so the preceding partition disconnects G with no rows deleted. This contradicts connectedness and proves claim 1. The bound does not assert that the next integer below the ceiling is attainable.

## Specialization to #199

For k=1 the known connectivity-one case applies. Let k≥2 and take b=k+1. Suppose m≥s+2; then mk≤sb implies s≥2k. Put r=s−2k and suppose r≤floor((k+1)/2), so r<k. The incidence budget forces m=s+2 and δ+e=r. Thus w≤δ≤r, h=2k+r−w, and h−2k−e=δ−w≥0. The Hamming lower bound becomes

    Σ_j d_j(h−d_j) ≥ m k(h−k) − r w(k+1).

Subtract k*h*(h−1)/2 from this last lower bound. With u=r−w, the difference is

    (r+3)k² − r²(k+1) + u*[r(k+1) + k(2r+5−u)/2] > 0.

For positivity, use r(k+1)≤(k−1)(k+1)<k², and 0≤u≤r. There are therefore disjoint full rows. There are r outside columns, and opposite full rows have distance at least 2k+2−2r>k. Deleting the w≤r<k short rows contradicts k-connectivity. This proves claim 2. A graph whose nontraceability is certified by such a cut must have at least twice this lower bound on |S| plus two vertices; e.g. κ=100 requires |S|≥251 and |V(G)|≥504.

## Prior art and checks

Column-by-column Hamming pair counting is classical; see [Lin–Moser–Chen, Lemma 26](https://moser-isi.ethz.ch/docs/papers/lin-smos-chen-2018-4.pdf#page=8) for a Plotkin-bound presentation. The attachment-graph projection and use of the deficit rows as a separator are the reductions here, not a new coding-theory identity. See [Erdős–Saks–Sós](https://www.renyi.hu/~p_erdos/1986-08.pdf) for induced-tree bounds and [the previous prior-art note](LINEAR-CUT-BARRIER.md) for scattering and WOWII status. No priority claim or Lean verification.

Run `node attachment-budget.js`: exact integer arithmetic checks 2,747,397 parameter triples for the #199 reduction, plus 21,790 saturation cases for the general theorem. This is arithmetic replay, not an exhaustive graph experiment. Next usable step: search the distance-threshold graph for vertex cuts on actual candidate attachment matrices at the new frontier, and separately pursue nontraceable graphs that have no component-count witness.
