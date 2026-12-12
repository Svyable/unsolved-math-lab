# Real Hardy upper bound: Lean-checked ordered overlap bridge

This closes the **finite rearrangement and triangle-inequality part** of the singular-value
alignment for [Kovalev (6.6)](https://arxiv.org/html/2607.17373v1#S6).
It is a formalization of a classical argument, not a novelty claim for the trace inequality.

## Exact kernel statement
HardyAlignment.ordered_overlap takes two antitone real sequences a,b, each zero at n,
and two real n×n arrays u,v, each with every row and column of squared norm one. It proves

    |Σᵢⱼ aᵢ bⱼ uᵢⱼ vᵢⱼ| ≤ Σᵢ aᵢ bᵢ.

These square-norm hypotheses are weaker than requiring orthogonality. The proof is:
1. |uᵢⱼvᵢⱼ| ≤ (uᵢⱼ²+vᵢⱼ²)/2, hence the overlap array has sums ≤1 on both axes.
2. For two nested index sets S,T, the total overlap on S×T is at most
   min(|S|,|T|)=|S∩T|, by using the smaller side's marginal bounds.
3. The sorted sequences decompose by finite telescoping into nonnegative mixtures of
   initial-segment indicators. Linearity promotes the rectangle comparison to the
   product of both sequences. The triangle inequality removes the overlap signs.

## Application and scope
For written SVDs A=U diag(a) Vᵀ and B=W diag(b) Zᵀ, expand the Frobenius pairing
in the two orthonormal bases. It is exactly Σᵢⱼ aᵢ bⱼ (UᵀW)ᵢⱼ (VᵀZ)ᵢⱼ.
The arrays UᵀW and VᵀZ are orthogonal and so meet the four checked hypotheses.
The ordered product on the right is attained by taking both matrices diagonal.
This gives the algebraic reduction without importing Birkhoff's theorem.
The written SVD interface is not itself Lean-checked here: proof-producing
SVD coordinates, trace expansion and orthogonal norm invariance still need to
be wired to the spherical moment work, and the continuous box certificate
is separate. No full Lean verification of (6.6) is claimed.

## Reproduce
Use the same pin as the Gaussian-polar bridge: Lean 4.33.1, Mathlib
0df444a360eaa60ab8c11dca51a86af692955474. With the cached dependencies installed:

    lake env lean -DwarningAsError=true research/hardy-matrix-upper/lean/Alignment.lean

All five printed audits report only propext, Classical.choice and Quot.sound.
