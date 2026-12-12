# Double-overlap ratio components

Status: finite Lean theorem, not a resolution of f3(13)=13. Parent PR151 at 4ec9f12082b2a66ccd91c198be8f6ef7398510a0. Imports its actual marks, Nbr, Circuit and span_card. The graph and finite normalization are problem-specific formulations; no priority claim for classical gcd or graph arguments.

Let S be a finite set of positive strides, G the union of their complete multiple sets in the strict integer window (k,k+3N), and B=|G|-1. Join two rows if they have two distinct common marks. For an edge a,b the positive difference between the common marks equals i*a=j*b, with 1<=i,j<=B, because every intermediate multiple lies in G. Also lcm(a,b)+2<=3N. If S is minimally Hall-deficient with s rows, B=s-2, so the edge coefficients are at most eleven for s=13.

For a path of length l, multiply the edge identities. There are positive i,j <= B^l such that a*i=c*j. Moreover i,j divide (B!)^l (path_factorial_ratio). Consequently every prime p>B has the same prime-power divisibility at both ends of the path. The path uses the original row set and exact marks, not an abstract CRT surrogate.

New finite normalization: take any finite subset C of rows, a in C positive, and suppose each c in C is reachable from a by a path of length <=L in S. Put F=(B!)^L. The path theorem implies a divides c*F for every c in C. Taking their gcd gives a divides gcd(C)*F. Cancelling the positive gcd proves

    a/gcd(C) divides F.

Thus the normalized stride belongs to a finite divisor lattice depending on the obstruction size and path length rather than the endpoint N. If C is an actual connected component, finite shortest paths provide a length bound (graph-theoretic application written; theorem has an explicit path-length hypothesis). The full Hall graph is not asserted to be double-overlap connected. Different components can have different unbounded common scales. Eliminating all thirteen-row profiles still needs cross-component incidence and arithmetic or independently checked linear certificates. No solver verdict is imported.

Falsifier: actual k=130,N=13,strides 11,13 share only mark 143 and the complete union has five marks. No positive i,j<=4 satisfy 11*i=13*j. A single common mark cannot be substituted for double overlap. The control is kernel checked.

Reproduction: independent parent submodule pin Lean 4.35.0-rc2 / Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55. Rebuild MinimalDual into an isolated temporary directory and compile OverlapRatio with warnings fatal. Eight named standard-only axiom reports. Both normal and optimized Python replays exercise actual windows, all row subsets, graph paths, gcd normalization and the single-overlap control. No full repo build, remote CI success, priority or merge claim.
