# A linear barrier for separator-based counterexamples to WOWII #199

Let G be a finite simple connected graph of order at least two, with vertex connectivity k and largest induced tree order t. Under the WOWII #199 hypothesis t ≤ k+2, any S with c(G−S) ≥ |S|+2 has

    |S| ≥ floor((7k+2)/3)+1.

In particular, the order of a counterexample witnessed by this component-count condition is at least 2 floor((7k+2)/3)+4. This does not rule out nontraceable graphs without such a cut. The k=1 case is vacuous by the known traceability theorem (or the cograph case in the main note).

## Proof for k ≥ 2

Use the pair rule in [the earlier non-clique cut note](NONCLIQUE-CUTS.md). For x in S, the row R_x is the set of components of G−S it meets. Every row has size at most k+1 and every column has degree at least k. If x,y are adjacent or their rows overlap, then their Hamming distance is at most k. The pair rule uses an edge or a shortest path through the shared component, with a leaf from each component met by only one endpoint.

Put s=|S| and m=c(G−S). The incidence count mk ≤ E ≤ s(k+1) forces s≥2k. Suppose s is below the claimed barrier and put r=s−2k, so 0≤r≤(k+2)/3. Then r<k, forcing m=s+2. The incidence budget has slack r. At most w≤r rows are short (of size below k+1); call the other h=s−w rows full. Each column has full-row degree d between k−w and k+r: its total degree is at least k and no column can exceed k+r because the entire surplus above mk is at most r.

**Two full rows must be disjoint.** Otherwise every pair of full rows has Hamming distance at most k. But (d−(k−w))((k+r)−d)≥0 and h=(k−w)+(k+r), so d(h−d)≥(k−w)(k+r). Counting the total Hamming distance by columns would give

    k*h*(h−1)/2 ≥ m*(k−w)*(k+r).

The right side minus the left is decreasing in w (its one-step difference is −m(k+r)+k(h−1)<0), so its minimum is at w=r. There the difference simplifies to k²(r+3)−r²m. For k≥3, r≤(k+2)/3 implies m≤3k (check k=3 directly), so the difference is at least 3k²−2kr>0. For k=2, r=0 or 1 gives positive values directly. This is a contradiction.

**Those two rows disconnect the attachment system.** Let A and C be disjoint full rows, so their union leaves exactly r columns outside. No row can meet both, since the sum of its distances to A and C is at least 2k+2 while each distance would be at most k. No row can miss both, since even the smallest row has size ≥ k+1−r>r. This partitions the rows into two sides. Two cross-side rows can share at most r columns, and their sizes sum to at least 2(k+1)−r because the total deficit over all rows is at most r. Their distance is at least 2k+2−3r. If this is greater than k, there is no edge or shared component across the sides and G disconnects.

**The boundary equality cannot occur either.** If 2k+2−3r=k, then k=3r−2≥4. Any cross pair with an edge or a shared component must use all r missing incidences as its combined deficit and must share all r outside columns. At least one compatible cross pair exists by connectedness. Therefore the total deficit is exactly r, and all columns have degree exactly k. If both rows in that pair are short, only that pair can be compatible across the sides. No other row can meet any outside column (it would be compatible with the opposite member of the pair). Those columns would have degree two, impossible. Otherwise the pair consists of one short row D and a full row opposite it. Every compatible cross pair must contain D and a full row opposite it meeting all outside columns. Every row other than D that meets any outside column lies on the side opposite D: on its own side it would be full and compatible with the full row in the chosen pair, a contradiction. With each outside column having degree k, exactly k−1 opposite-side rows meet them, and each meets all of them. Delete those k−1 vertices. No cross edges or shared components between surviving cut rows remain. Both of the original disjoint full rows A and C survive since neither uses an outside column. This violates k-connectivity.

## Scope, prior art, and next reduction

- [DeLaViña’s source catalog, #199](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=118) explicitly lists the original conjecture open. [DeLaViña–Pepper–Waller](https://www.uhd.edu/documents/academics/sciences/ind-radius-hamiltonian-pathsdec.pdf#page=29) give the same statement. [Formal Conjectures #8949](https://github.com/google-deepmind/formal-conjectures/pull/8949) gives the connectivity-at-most-one case, not the general theorem.
- [Douglas West’s problem notes](https://dwest.web.illinois.edu/regs/graffiti.html) already identify sharpness of the original hypothesis via the complete bipartite pair K_{k,k+1} and K_{k,k+2}. Credit that prior observation; the sharp join examples in our main note illustrate the separate path-cover inequality and are not a new sharpness claim for #199.
- [Erdős–Saks–Sós](https://www.renyi.hu/~p_erdos/1986-08.pdf) study induced trees and connectivity; [Jamrozik–Kalinowski–Skupień](https://kam.mff.cuni.cz/~chvatal/2024/wild%20graphs.pdf) use scattering in the study of maximal non-Hamiltonian graphs. The prior-art pass found no matching cut-size barrier, not a proof of novelty.
- Above the new threshold, compatible cross rows may have some slack. Track the total row deficit and the outside-column attachment patterns to constrain any search at the next size.
- Run `node linear-cut-arithmetic.js` to replay 530,547 integer checks for k≤300. The argument above is unbounded; the script is a cross-check of the arithmetic, not a graph search or Lean proof.
