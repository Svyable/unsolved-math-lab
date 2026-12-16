# Integrating the insertion matching improves the deletion barrier

## Statement and scope

Let D be a perfect cyclic difference set of size m modulo v, cut into [0,v), and let x be a new integer in [0,v) outside D. Retain B⊆D with d=m−|B|. If B∪{x} is linear Sidon, write Δ for the largest absolute interval count error of D from continuous uniform density m/v, and γ=max(x/v,1−x/v). Then

    (m−4d−4Δ)_+² ≤ 8m[(2+|2x/v−1|)Δ + 4γ d].

In particular, uniformly in the cut and inserted x,

    d ≥ ((5−2√6)/4−o(1))m ≈ (0.025255−o(1))m.

This independently reconstructs the reported insertion matching argument and improves the reported 1/72 constant by using all witness thresholds. It does not cover insertions that extend the ambient circumference, prove a new Sidon coefficient, or assert priority.

## Matching and witness charges

For each y∈D, choose the unique ordered u,w∈D with u−w=x−y modulo v. Then x+w=y+u modulo v. Swapping y,u preserves w, so y↦u is an involution, allowing singletons. Different unordered orbits have distinct witnesses w: equality of sums modulo v forces equality of unordered pairs, by perfect ordered-difference uniqueness. A deletion can therefore disrupt at most two orbits, one by membership and one by witness, affecting at most four vertices. Call every other orbit intact.

Every intact orbit must wrap, since a zero winding gives the actual integer sum collision x+w=y+u with x outside D. If y≤x≤u (or vice versa), the mismatch has absolute value strictly less than v, so wrapping is impossible. When y,u<x, wrapping gives w=v+y+u−x; when y,u>x, wrapping gives w=y+u−x−v. For

    g(y)=x−2y if y<x, and 2y−x−v if y>x,

the orbit's mean potential is respectively v−w or w. These identities also hold for singleton orbits. Outside intact orbits g is bounded below by −γv, so their combined potential is at least −4γdv.

## Integrate rather than selecting one threshold

There are at least m−4d intact vertices. Assign each the normalized mean potential τ of its orbit. The number with τ≤t is at most 4tm+4Δ, for 0≤t≤1/2: a low-cost witness lies within tv of one of the two ends, there is at most one orbit per witness, and at most two vertices per orbit. Integrating the lower bound (m−4d−4tm−4Δ)_+ on the number of intact vertices with τ>t gives total intact potential at least v(m−4d−4Δ)_+²/(8m). The positive range of that bound fits in [0,1/2].

Meanwhile the integral of g over [0,v) is zero, and g has variation 2v+|2x−v|. Integration by parts against the discrepancy function bounds |sum_D g| by (2v+|2x−v|)Δ. Comparing the two bounds gives the stated inequality.

For perfect D, squaring each nontrivial Fourier coefficient yields m−1, by summing the unique nonzero differences. The Fourier coefficients of an interval are bounded by the geometric progression formula, and their absolute sum divided by v is O(log v) (sum reciprocal frequency distances). Thus Δ=O(√m log v)+O(1)=o(m), uniformly in intervals. Divide the inequality by m² and use γ≤1; any subsequential deletion ratio δ<1/4 must satisfy (1−4δ)²≤32δ. Its smaller root is (5−2√6)/4. Ratios ≥1/4 already satisfy the asymptotic claim.

## Replay and next gate

Run `node research/sidon-three-defect/insertion-integrated.mjs`: 4,049 outside-point/cut choices, 16,983 witnessed orbits and 526,253 survivor subsets in the weaker all-intact-orbits-wrap relaxation. It uses the scaled exact discrepancy of each fixture and verifies the finite inequality. The analytic argument and integrated estimate are written proofs, not Lean-certified. Next: use more information about witness multiplicities and where disrupted vertices sit; the current denominator assumes four lost vertices per deletion at the most unfavorable location.
