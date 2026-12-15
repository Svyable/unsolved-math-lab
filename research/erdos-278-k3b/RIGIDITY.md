# K3b rigidity: unconditional equality criterion

**Status:** independently specified Lean extension of the verified counting core at commit `3306055582242c41c085b2328c126b32a3532208`. Check the **new** exact-head workflow before claiming it is kernel certified.

Let (b\ge3), (d\in\mathbb N), (b-2<2d). Every two-color assignment to the edges of the complete three-by-(b) bipartite graph defines (m_2) monochromatic two-edge matchings and (m_3) monochromatic three-edge matchings. Define (U=3bd^2-dm_2+m_3). The certified parent gives (U\le3bd^2-b(b-1)d).

**Rigidity theorem:** Equality holds if and only if (m_3=0). The theorem has no existence, density, asymptotic, or probabilistic premise. Its proof multiplies the exact parent identity
((b-2)m_2=b(b-1)(b-2)+2m_3)
and the integer equality (dm_2=b(b-1)d+m_3) to obtain ((2d-(b-2))m_3=0), then uses the strict coefficient inequality. The proof checks both directions in Lean.

**New equality family:** the first row is uniformly `true`, the third uniformly `false`, and the middle row is `true` only in column zero. The middle row is nonconstant; nevertheless (m_3=0) for every (b). Thus the row-split extremizer is not unique. Avoid claiming row-constancy from equality.

**Exact falsifier:** replacing the strict condition by (b-2\le2d) fails. For (b=4,d=1), color all edges alike: (m_2=36,m_3=24); nevertheless (U=0), exactly the claimed optimum.

**Bridge boundary:** this is a full unconditional theorem for the matching-polynomial optimization problem. It does **not** prove the arbitrary-cylinder refinement, inclusion-exclusion transport, nonuniform-prime CRT density, or the general Erdős #278 conjecture. The existing source of the matching-polynomial framework is the independently implemented and previously cited finite coloring model; no third-party code is copied.

Reproduce from this directory using the exact pinned Lean 4.33.1: compile `K3bMatching.lean` and `K3bRigidity.lean` with `-DwarningAsError=true`, audit all six new named theorem axioms using `audit_rigidity.py`, and recheck `K3bRigidity` using `leanchecker`. The workflow enforces exact-head checkout and independently runs the exhaustive Python enumeration for b=3,4,5 plus the strict-boundary falsifier.
