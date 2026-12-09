# Four-dimensional topology: exact replay and evidence docket

Status: **needs-check** (author replay, not independent review). No conjecture is solved.

## Source and scope

Lin–Martelli, [Symplectic Four-Manifolds and Hyperbolic π-Orbifolds](https://arxiv.org/html/2610.15698v1), §§2.1–2.2. The computational object is the transcribed quaternion/color model, not an independent verification of the paper or of the cohomology bridge.

Run `python3 research/4d-topology/lb_exact.py` (Python 3.10+, no packages, do not use -O). Author execution: exact checks passed, with 120 vertices, 720 edges, 1200 triangles, 600 tetrahedra and independent vertex colors. Coordinates are twice the original unit quaternions in Z[phi], phi²=phi+1. This removes floating point tolerances entirely. The graph and rank calculation still depend on correct source transcription and the Suciu–Trevisan formula.

| Color subgroup H | χ | b1 | b2 |
|---|---:|---:|---:|
| {0} | 1088 | 51 | 1188 |
| {0,15} | 544 | 15 | 572 |
| {0,48} | 544 | 21 | 584 |
| {0,63} | 544 | 25 | 592 |
| {0,127} | 544 | 23 | 588 |
| {0,15,48,63} | 272 | 5 | 280 |

Free nonzero orientation-preserving color elements: 15, 48, 63, 127. The maximal subgroup is unique within this color action, not necessarily within the full isometry group. A symplectic form on any quotient lifts along its unbranched covering. The smallest quotient has signature zero if it is the closed oriented hyperbolic manifold described by the model; its almost-complex canonical square would be 544.

## Prior exploratory findings to recover, not promote

The earlier float-based experiment reported 640 orientable ridges, a ridge span rank of 350, 180 facet hypersurfaces with min b1=6, and branch-sign feasibility in a 158×200 relation model. Its solver output was checked against its integer matrix, but neither the rank nor the geometric relation model has independent validation. In particular, feasible signs are not a characteristic class, let alone a basic class or a symplectic form. The raw solver archive is not embedded; its 200-sign witness is preserved in lb_branch_check.py, which reconstructs the 158 integer rows using the exact model and checks the witness without NumPy or a solver. Run python3 research/4d-topology/lb_branch_check.py.

## Next executable obligations

1. Independently transcribe quaternion/color table; compare exact edge set and stabilizers with this script.
2. Prove free-action criterion from all face stabilizers and prove transfer/character formula applies to each quotient. Audit the orientation character.
3. Construct integral cellular boundary matrices including sign conventions; verify d²=0, rational Betti numbers, integral torsion, cup product and Poincaré duality. Do not infer the integral lattice from rational ranks.
4. For the branch sign model, certify surface orientation, normal Euler number and every relation from integral cycles. Admissible class must be characteristic with required square. A nonzero SW invariant or explicit symplectic form is a separate obligation. Finite sign feasibility is only necessary for a form making all chosen branch components symplectic.
5. SR-001: audit the smooth-slice certificate for 18_nh00000601 ([Oliveira-Smith](https://arxiv.org/abs/2603.23717)); obtain a precise knot diagram and marked band-move certificate. No finite failed search proves non-ribbon. [Sano](https://arxiv.org/abs/2612.02249) is a potential tool, not a ribbon-specific invariant.
6. GEO-001: 8(-E8)+11H, rank 86/signature -64, is a numerical target only. Check latest Pin(2) bounds ([Hopkins–Lin–Shi–Xu](https://arxiv.org/abs/1812.04052)). Rank 20/signature -16 is impossible for a closed smooth spin manifold by Furuta. No orbifold loophole.
7. Schönflies: test the abstract connected-sum inverse reduction, not the assertion that an exotic punctured sphere embeds in standard S4. Twist-spin determinant one does not imply group Z. Standard S4 already admits a 0/4 handle decomposition. Any recent exotic-sphere announcement requires full primary proof review before promotion.

## Formalization

See formalization/lean/Topology4DArithmetic.lean for a deliberately small Lean candidate. It is standalone Lean 4 (pinned v4.19.0), **not compiled in this environment**, and exhaustively checks the 32 subsets of the allowed finite color list rather than formalizing the geometric construction. No sorry/axiom intended. The CI workflow runs both Python replays and the Lean module, including its axiom audit. Kernel acceptance remains pending until CI reports success.
