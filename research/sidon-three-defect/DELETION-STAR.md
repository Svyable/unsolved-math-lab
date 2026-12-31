# One deletion can clear arbitrarily many Sidon completion conflicts

## Exact obstruction to a counting move

For every r ≥ 1 there are disjoint integer Sidon sets E and M, with all of E to the right of M and with disjoint nonzero signed difference sets, such that E ∪ M has precisely r unordered pair-sum collisions. All r are mixed triples through the same middle point, zero. Deleting zero makes E ∪ M Sidon. If zero must stay and all endpoints are retained, exactly r middle deletions are necessary and sufficient.

Take L=5^(2r), m_j=L+5^j for j=0,…,2r−1, and put

    M = {0,m_0,…,m_(2r−1)},
    E = {e_i=m_(2i)+m_(2i+1) : 0≤i<r}.

Each e_i > max M. In base 5 the coefficient at position 2r of a point is 0, 1 or 2 according as it is zero, a middle leaf, or an endpoint; the sum of any two such digits is at most 4. The lower digits are zero or one in every point, so addition never carries. At high digit 0 or 1 there are no collisions. At 2 the two options are two leaves, or one endpoint with zero. Two unordered leaves are recovered from the lower digit multiset; the endpoint paired with zero matches precisely its own two leaves. At 3 there is one endpoint and one leaf; among the three lower digit occurrences there is exactly one complete designated pair, whose endpoint and remaining leaf are recovered. At 4 there are two endpoints, determined by the multiplicities of their designated pairs. This checks all pairs, including repeated elements. In particular each set is Sidon and E × M has distinct sums; equivalently the nonzero signed difference sets are disjoint. The only collisions are e_i+0=m_(2i)+m_(2i+1). All leaf pairs are disjoint, proving the two deletion statements.

This does not contradict the [three-conflict bound for a fixed pair](COMPLETION-OVERLAP.md): different conflicts share the anchor, but no pair. Hence bounded pair overlap and the elementary cross-difference obstruction, even together, cannot yield an endpoint-independent bound on one deletion's payoff. This sparse construction does not model a near-full Singer middle and gives no new Sidon constant.

## Verification and next handoff

Run `node research/sidon-three-defect/deletion-star.mjs`: 65 exact fixtures (r=0 control through r=64), 2,080 designated conflicts checked, no unexpected pair sums. General proof above is written; the star family has not been checked in Lean.

Formalizer handoff: prove the carry-free digit recovery lemma or its finite multiplicity-vector version first. The already checked `CompletionOverlap.lean` supplies the cross-difference equivalence. Research handoff: test whether a dense Singer core limits the mass of conflicts concentrated at a small deletion set. Merely improving pair codegree cannot do it. For a midpoint z used as the isolated middle summand, the count is the intersection of E+z with the restricted two-leaf sumset of M; E+z is disjoint across z under the cross-sum hypothesis. Look for a *distribution* bound on these intersections, not just their total.
