# Short-band ownership ledger at Umaru saturation

Date 2026-12-10. Written conditional asymptotics; exact finite replay passed. No Lean certification, improved upper bound, priority claim, or forced bad window. Follow-up to UNIFORM-BULK-INVERSE.md at b6074f82185e3af0d45b28dc0e923639f8b206b3, BOUNDARY-RENEWAL-INVERSE.md, and BULK-CLUSTER-BUDGET.md. This concerns the current 2sqrt(2)/3 coefficient, not saturation of a fixed HZ certificate.

## 1. Full short-distance occupation, to second order

Assume actual integer Sidon sets A in [1,N], k=sqrt(N)+(2sqrt(2)/3+o(1))N^(1/4). Let M=floor(sqrt(2)N^(3/4)), and use the unnormalized boxcar smoothing S and projection Q in BOUNDARY-RENEWAL-INVERSE.md.

A positive difference d<M contributes to ||S||² the exact weight

    W_M(d) = 2 ∫_0^1 4r (rM-d)_+ dr
           = (4M/3) (2-3d/M+(d/M)^3)
           = (4M/3) (1-d/M)^2 (2+d/M).

The diagonal term is (4/3)kM. Summing W over every positive d<M gives the published energy upper bound M²+(4/3)(k-1)M+1/3 after adding the diagonal. By Sidon uniqueness, the exact difference between this bound and ||S||² is sum W_M(d) over missing d. The projection lower bound at saturation differs from the same upper bound by o(N^(5/4)). Hence this nonnegative missing-weight sum is o(N^(5/4)).

For any fixed b<1, W_M(d) is at least (4M/3)(1-b)^2(2+b) when 0<d<=bM. Consequently

    # {1<=d<=bM : d not in Delta(A)} = o(sqrt(N)).

This is stronger than saying the occupied fraction tends to one. It controls the absolute error on the scale of the endpoint-internal and endpoint-cross ledgers. It holds jointly for all subbands of [1,bM] with the same error bound; no assertion at b=1, where the weight vanishes quadratically.

## 2. Delete only the two microscopic endpoint atoms

Choose the shrinking endpoint clusters E_L,E_R as in BOUNDARY-RENEWAL-INVERSE.md; diameters o(M) and each size (1/sqrt(2)+o(1))N^(1/4). Let C=A\(E_L union E_R). With the normalization of that inverse theorem, C's two boundary measures converge vaguely to nu_c=(1/2)(dU-delta_0). This follows by subtracting each cluster's convergent mass at 0. There is no atom at 0 in nu_c.

For fixed 0<a<b<1, the number of pairs at distances in (aM,bM] with an endpoint in E_L or E_R equals

    (U(b)-U(a)+o(1)) sqrt(N).

Proof: for each left cluster mark the admissible C partners lie between positions aM+o(M) and bM+o(M), uniformly in the mark. Squeeze by a fixed enlargement and shrinkage of the interval and apply the atom-free boundary convergence, then let the enlargement vanish. Multiplying the cluster mass (1/sqrt(2))N^(1/4) by the partner mass ((U(b)-U(a))/sqrt(2))N^(1/4) gives half the asserted count; reflect for the other endpoint. Internal cluster distances are o(M) and never in this band eventually. Distances between the two ends are ~N, so never counted. For the band (0,bM], the cluster-cross contribution is (U(b)-1+o(1))sqrt(N), by the same squeeze at zero using the atom-free limit. Add the two clusters' internal unordered pair counts, (1/2+o(1))sqrt(N).

All of these distances are distinct and disjoint from Delta(C). Combining with section 1 gives the exact second-order band law

    # {aM<d<=bM : d in Delta(C)}
      = (b-a)M - (U(b)-U(a)+o(1))sqrt(N),  0<a<b<1;
    # {0<d<=bM : d in Delta(C)}
      = bM - (U(b)-1/2+o(1))sqrt(N),  0<b<1.

Floors change the leading terms by O(1). Since U(t)=exp(t) for 0<=t<1, the missing-difference measure of C, rescaled by d/M and divided by sqrt(N), converges locally on [0,1) to

    (1/2)delta_0 + exp(t) dt.

This is a *prescribed* depletion measure, not just a lower bound on its total mass. It is not a statement about cyclic differences.

## 3. Every moving interior cut has a prescribed crossing ledger

Take any cuts c_N with min(c_N,N-c_N)/M -> infinity. For fixed 0<=a<b<1 let X_C(c_N;a,b) count ordered-by-position pairs x<=c_N<y of C with aM<y-x<=bM. The moving-window inverse implies the normalized count measures on [c_N-bM,c_N] and [c_N,c_N+bM], in their respective distance-from-cut coordinates, converge to Lebesgue measure on [0,b]. This is uniform along all allowed moving cuts; deleting the endpoint clusters does not affect these windows. Their product measures converge on the triangle-annulus a<u+v<=b, whose boundary has zero Lebesgue area. If a mark coincides with the cut, allocating it only to the left changes normalized pair counts by o(1). With kM/N~sqrt(2)N^(1/4), the exact asymptotic is

    X_C(c_N;a,b) = (b²-a²+o(1))sqrt(N).

Equivalently, the local crossing-distance measures divided by sqrt(N) have density 2t dt on (0,1). Because C is Sidon, these are distinct occupied distances, not multiplicities. If cuts are separated by at least bM, their crossing-pair distance sets in this band are disjoint.

An exact finite conservation identity (integer cuts c=1,...,N-1) is

    sum_c X_C(c;a,b) = sum_{d in Delta(C), aM<d<=bM} d.

Using section 2 and a Riemann/Stieltjes sum, for fixed 0<a<b<1 this is

    sum_{aM<d<=bM, integer d} d
      - (M sqrt(N)) ( ∫_a^b t exp(t) dt + o(1) ).

The sum over all integer distances is intentionally left exact (rounding O(M) is negligible). For a=0 the same holds, with the atom contributing zero to the first moment. The aggregate depletion is therefore pinned to the crossing ledger. The deficit per cut averaged over the whole interval is only order N^(1/4), while the leading crossing count is order sqrt(N). It is not yet a macroscopic local imbalance. The leading moving-window inverse has error o(sqrt(N)) in the pair ledger; summing that estimate over a growing number of cuts cannot by itself see the prescribed second-order depletion. This identifies the missing scale of a putative contradiction rather than falsely inferring a gap.

## 4. Falsifiable next target

Use an arithmetic constraint that couples the distance sets of multiple nearby or widely separated cuts, not just their cardinalities. For a saturation sequence the middle must simultaneously realize:
- exponential second-order short-band depletion with a half-unit atom at zero;
- a uniform crossing-distance ledger at every moving interior cut;
- disjointness of the crossing-distance sets at sufficiently separated cuts;
- exact global first-moment conservation.

A contradiction would require showing these constraints cannot hold for actual integer Sidon sets (or that the middle must incur additional missing short distances of order sqrt(N), or an O(N^(1/4)) mark-count discrepancy on a moving transition-scale window). No such contradiction is established here. In particular one cannot sum uncontrolled o-errors over N^(1/4) disjoint windows to claim a second-order loss.

## 5. Finite replay

Run `node research/sidon-three-defect/short-band-ledger-replay.cjs`. Exact finite arithmetic was executed independently on every Sidon subset of [1,N] for N=1,...,11: 905 sets, 8,443 weighted-deficit checks, 45,246 cut conservation checks, 255,590 ownership partition checks. The replay checks the polynomial energy identity after multiplication by 3M², and exact pair/distance counting. It does not check the asymptotic limit or establish realizability.
