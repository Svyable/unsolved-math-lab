# Finite-cover screen for a non-native Floer cut

This is a reduction for a future search in the genuine real-hyperbolic Lin–Martelli covers, not an exclusion of U, V, or any residual action. It separates two questions: finding an embedded L-space and making a degree-one lift of that L-space nonseparating.

## Regular-cover test

Let an oriented closed connected 4-manifold M split as A ∪_Y B along a connected two-sided separating Y. Use base paths through Y. For a surjection ρ: π₁(M) → Q to a finite group let H_Y, H_A, H_B be the images of the three groups. In the connected regular cover defined by ker ρ, the cut graph has vertices Q/H_A and Q/H_B and edges Q/H_Y, with the natural coset incidences. This follows by path lifting; no π₁-injectivity hypotheses are needed. A component over Y has cover degree |H_Y|, and it is nonseparating precisely when its edge is not a bridge.

The graph is connected and edge-transitive. If either index [H_A:H_Y] or [H_B:H_Y] is 1, every edge has a leaf endpoint, so every lift separates. If both indices exceed 1, no edge is a bridge: otherwise every edge is a bridge by transitivity, so the finite connected graph would be a tree without leaves. This argument also allows parallel edges. For Y already nonseparating, every lift in *any* finite cover is nonseparating: cut along Y, direct each edge from the positive boundary to the negative boundary, and weight it by the covering degree over Y. The cut components cover the connected downstairs cut-open manifold. At each vertex the incoming and outgoing weights are both its covering degree, so a bridge would have positive net flow across one component after deletion, impossible.

## Exact degree-one criterion and an easy sufficient test

A separating Y has a nonseparating degree-one lift in some connected regular finite cover iff both relative groups
`π₁(A)/⟨⟨im π₁(Y)⟩⟩` and `π₁(B)/⟨⟨im π₁(Y)⟩⟩`
have nontrivial finite quotients. Necessity is the index test with H_Y=1. For sufficiency use van Kampen to combine a surjection from each relative group to a nontrivial finite group Q_A and Q_B. Send A to the first factor and B to the second in Q_A×Q_B. The graph is K_{|Q_A|,|Q_B|}, and its first Betti number is (|Q_A|−1)(|Q_B|−1). Thus one can screen a candidate cut by computing the two cokernels of H₁(Y; F_p) → H₁(piece; F_p), allowing different primes on the two sides. Nonzero on both sides is a sufficient certificate; zero for all primes does not rule out nonabelian finite quotients. If Y is a rational homology sphere and b₁ is positive on each piece, the two free abelian characters already give such quotients.

By [Mukherjee, Theorem 1.3](https://msp.org/agt/2025/25-6/agt-v25-n6-p03-s.pdf#page=13), an embedded L-space in a closed symplectic 4-manifold must separate. A symplectic form on M would pull back to the regular cover. Consequently an L-space Y and the two relative finite quotients obstruct symplecticity of M, with no need to establish positive b₂⁺ on both cut pieces. This is a cover-based alternative to the admissible-cut route of [Agol–Lin and subsequent explicit dodecahedral examples](https://arxiv.org/abs/2208.01542). The reduction uses standard covering graph and Floer results; no priority is asserted.

## Application boundary

- The native walls previously screened in X, U, V and W have positive b₁, and transfer forbids any of their finite covers from being L-spaces. The graph test does not change that.
- For the mixed A₁ resolutions, the boundary of an exceptional disk bundle is RP³, but that piece is simply connected and fails the degree-one test automatically. Using just one exceptional link does not produce a nonseparating L-space via this argument.
- A new search should start with a certified **non-native** embedded Floer L-space and record both relative quotient tests. Merely taking a finite cover of an immersed wall to make it embedded does not ensure that the actual embedded lift is an L-space. No such non-native embedding has been found here.
