# LeBrun: Lin–Martelli's 128-cell cover

**Question:** Can a closed real-hyperbolic four-manifold admit a symplectic form? LeBrun's all-Seiberg–Witten-vanishing conjecture is stronger than nonsymplecticity. The [Davis manifold is ruled out](https://arxiv.org/abs/2503.08536). The symplectic base orbifold of [Lin–Martelli (2026), §§2.2–2.5 and Remark 0.1](https://arxiv.org/html/2610.15698v1) is not a real-hyperbolic manifold, but its 128-cell cover is. The authors leave symplecticity of that cover open; their obstruction is to the pulled-back canonical Spin-c family, not every structure.

Run from repository root:
```sh
python3 research/lebrun-hyperbolic-4/audit.py | diff -u research/lebrun-hyperbolic-4/expected.json -
```

The exact quadratic-integer reconstruction and [induced-subcomplex formula](https://arxiv.org/abs/1311.7056) give b1=51, b2=1188, with final deck-involution eigenspaces of dimensions 400 and 788. The 200 ramification surfaces are fixed by that involution; their evaluations on anti-invariant classes vanish. The chamber-graph cut threshold is 30 whole facet types, not a theorem about unrestricted separation or the existence of a hypersurface at the threshold.

At a Klein-four isotropy point of the composite cover, the tangent representation has four distinct real characters. A wedge of two different characters is nontrivial, so no invariant two-form is nonzero there. This rules out a symplectic form invariant under the full composite deck action, not a non-invariant symplectic form.

**Next test:** construct embedded surface classes with nonzero anti-invariant projections and compute their genera, squares, and adjunction constraints. The current script does not compute Seiberg–Witten invariants.
