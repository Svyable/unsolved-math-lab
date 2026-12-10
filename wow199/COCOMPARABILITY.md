# Cocomparability graphs: an ordered attachment bound and a full case of WOWII #199

**Theorem.** Let G be a connected noncomplete cocomparability graph. Write k=κ(G) and b=t(G)−1, where t is the largest induced-tree order. Every vertex cut S, with s=|S| and m=c(G−S)≥2, satisfies

    m ≤ b + floor((b−1)(floor(s/k)−1)/2).

Consequently, if t≤2k+2, then the scattering number sc(G)≤t−1−k and the minimum number p(G) of vertex-disjoint paths covering G satisfies p(G)≤max(1,t−1−k). In particular **WOWII #199 holds for all cocomparability graphs**, including interval and permutation graphs. Complete graphs give the path conclusion directly. The unrestricted conjecture remains open.

## Proof of the ordered attachment bound

Represent G as the incomparability graph of a finite partially ordered set. Any two components C,D of G−S are comparable in a uniform direction: for a fixed vertex of D, the direction of comparison cannot change along an incomparability edge of C by transitivity, and then the same argument applies along a path in D. Order the components C_1,…,C_m increasingly. Thus every vertex of C_i is less than every vertex of C_j for i<j.

For each x in S, the components to which x is comparable everywhere also have a uniform direction against x by the same argument. Those lying entirely below x form an initial segment of length p_x and those entirely above x form a final segment of length m−q_x. Hence x's attachment row is the consecutive block R_x={p_x+1,…,q_x}; the block can be empty. Use the closed real interval [p_x,q_x] and the doubled center f(x)=p_x+q_x. Every row has length at most b by the induced-star argument.

If two vertices x,y of S are adjacent, their closed intervals overlap: otherwise, say q_x<p_y, and component C_(q_x+1) lies above x and below y, forcing x<y. If they share a component, overlap is immediate. For overlapping closed intervals (including zero-length intervals), |f(x)−f(y)| is at most the Hamming distance between the two rows: that distance is |p_x−p_y|+|q_x−q_y|. By the induced-backbone argument in [the non-clique-cut note](NONCLIQUE-CUTS.md), an edge or a shared component implies Hamming distance ≤b−1. Thus every projected path step changes f by at most b−1.

Choose a vertex in C_1 and a vertex in C_m. By Menger, there are k internally vertex-disjoint paths between them. List each path's vertices of S in order. Consecutive listed vertices are adjacent or meet a common component of G−S (the segment between them has no internal S-vertex). The first row of each path meets C_1 and has f≤b; the last meets C_m and has f≥2m−b. The k lists are disjoint, so one has at most floor(s/k) vertices. Its total possible change in f proves 2m−2b≤(b−1)(floor(s/k)−1), as claimed. No assertion about disjointness of projected components is needed.

Since s≥k and (b−1)/(2k)≤1 whenever t≤2k+2, the theorem implies

    m−s ≤ b−k + ((b−1)/(2k)−1)(s−k) ≤ b−k.

Taking the maximum over cuts proves the scattering estimate. The noncomplete assumption also gives b≥2, because any connected noncomplete graph has an induced three-vertex path.

## Further consequences and sharpness

- The [Deogun–Kratsch–Steiner theorem](https://www.sciencedirect.com/science/article/pii/0012365X95003595) gives p(G)=max(1,sc(G)) for connected noncomplete cocomparability graphs (see also the attribution preceding [Broersma et al., Theorem 1.1](https://research.utwente.nl/files/6777296/Broersma_et_al-2015-Journal_of_Graph_Theory.pdf#page=4)). This gives the path-cover bound above. Their separate Hamilton-cycle theorem gives a cycle for t≤k+1 and order at least three.
- On interval graphs, the negative-scattering part of [Broersma et al., Theorem 1.1](https://onlinelibrary.wiley.com/doi/10.1002/jgt.21832) applies too: if t≤k+1−q for an integer q≥1, the graph is (q−1)-Hamilton-connected in their terminology. In particular, for q=1 any pair can be the endpoints of a spanning path.
- These scattering and path-cover bounds are sharp in their stated range. For integers k≥1 and 2≤b≤2k+1, take the join of a k-clique with b independent vertices. This is an interval graph (k long intervals containing b disjoint short intervals), connectivity is k, induced tree order is b+1, and deleting the clique yields scattering b−k. The theorem gives the matching upper bound. The minimum path cover is max(1,b−k), also seen by alternating clique and independent vertices. West already notes the related sharp bipartite test for the original conjecture; no claim of new sharpness for #199.
- The ordered theorem does not need a poset once the rows are ordered intervals and every attachment-edge pair of closed intervals overlaps. This yields a separate sufficient condition on a graph's separators. The conclusion about Hamiltonian paths additionally requires a graph class where the scattering number is sufficient; no extension to arbitrary graphs is claimed.

## Provenance and audit

The poset/scattering route to Hamilton paths is classical; the contribution here is the induced-tree bound on movement of attachment centers along Menger paths, and the resulting explicit inequalities. Prior-art searches combining induced tree, cocomparability, scattering, and #199 located the transfer theorem, not this separator estimate or an existing resolution of the #199 restriction. This is not a priority claim. [The source catalog](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=118) still marks the original problem open. No Lean proof or external submission.

Run `node cocomparability-replay.js` to enumerate posets with a fixed linear extension up to six vertices by taking transitive closures of all forward-edge sets and deduplicating. The script directly computes induced-tree order, connectivity, scattering, and minimum path-cover size by subset dynamic programming from each graph. It checks 4,372 connected noncomplete graph presentations, 68,924 cuts, midpoint constraints on attachment edges, and 20 additional sharp examples. Presentations can correspond to isomorphic graphs; the finite replay does not replace the proof.
