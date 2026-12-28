# Actual first Neumann eigenvalue for the eccentric circular drum

For real d, r with 0 < r and |d| + r < 1, take the actual open unit disk
minus the **closed** radius-r disk centered at (d,0). Transport by the native
orthogonal representation of the complex plane to EuclideanSpace ℝ (Fin 2).
The native He–Tang–Wang Lipschitz domain is built from this set, not assumed.

The certified endpoint `EccentricPolya.SobolevTransverse.actualFirstEigenvalue`:
```lean
theorem actualFirstEigenvalue (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    (1-r^2)*(admissibleDomain d r hr hfit).mu 1 < 4
```
Here the donor's index zero is the constant eigenmode, and the eigenvalues are
ordered with multiplicity. Area is π(1−r²), so this is the strict first
nonzero-index planar Neumann Pólya inequality. It does not resolve higher
indices, all eccentric annuli, or the global planar conjecture.

## Proof spine

* `PolyaPlaneDomain`: measure-preserving orthogonal coordinates and exact
  physical integral transfer, with no spectral or Sobolev assumption.
* `PolyaSobolevTransverse`: construct the donor's actual complex weak Sobolev
  graph elements for the constant and transverse coordinate. Integration by
  parts (real Lipschitz) gives weak gradients; their L² representatives agree
  almost everywhere with the actual functions and derivatives.
* `PolyaSobolevMinMax`: complex two-dimensional injective linear trial span.
  The mass matrix is diag(π(1−r²), π(1−r⁴)/4); the energy matrix is
  diag(0, π(1−r²)). The exact strict positivity at E=4/(1−r²) invokes the
  donor's dimension-independent variational theorem. No real-only
  subspace shortcut.
* `PolyaSobolevGeometry`: fixed intermediate circle of radius
  (r+1−|d|)/2, radial segments to it, path-connectedness.
* `PolyaSobolevLipschitz`: explicit clipped square-root boundary graphs,
  inward normal for the outer ball, outward normal for the exterior of
  the CLOSED hole. Local chart clearance min(radius/2,
  (1−|d|−r)/2) ensures the other circle cannot intrude.
* `PolyaSobolevEigenvalue`: use actual native domain and the donor's
  variational/eigenvalue identity, not an assumed spectral bridge.

## Provenance and independent checks

The native Sobolev, compactness and min–max definitions/theorems are
He–Tang–Wang's Apache-2.0 [Neumann Pólya donor](https://github.com/QuanyuTang-alt/neumann-polya-high-dimensional-lipschitz/tree/c73533c791b258cb0515a394a20834ee372c51f8),
Lean 4.36, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
We use the dimension-independent infrastructure, never the donor's
high-dimensional sharp Pólya conclusion. The boundary profile construction
is credited to Mario Ullrich's Apache-2.0
[Lean-FunctionSpaces](https://github.com/mario-ullrich/Lean-FunctionSpaces/blob/5eadda557e3db231987b9def755695b4a83a89d2/FunctionSpaces/Domains/Lipschitz/LocalLipschitzGraphs.lean),
independently adapted here to the donor's orthogonal graph definition.

The earlier exact disk integral modules come from our source pin
e160921a78e65242e6b684234b976dfe752a682b. The reproducible workflow visibly
applies only v4.36 lemma renames and removes a single obsolete propext step
on an iff goal; all mathematical statements are identical.

The exact source proof pin bc68ff4cca4bfe836ef85370e3039bdc68550a1d
compiled and independently replayed all eight modules in
[run 52206160733](https://github.com/Svyable/unsolved-math-lab/actions/runs/52206160733).
All 35 named endpoints show only the three standard axioms
(propext, Classical.choice, Quot.sound). The run's final parser failed to
strip multiline audit whitespace; that parser is repaired here, without
changing any source theorem. No novelty claim or external registration.
