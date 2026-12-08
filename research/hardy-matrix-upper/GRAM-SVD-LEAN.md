# Ordered square SVD and the unconditional diagonal bridge

The matrix-reduction layer of the [upper Hardy proof](ALL-DIMENSIONS.md) no longer assumes supplied orthogonal decompositions. [GramSVD.lean](lean/GramSVD.lean) proves all four statements:

1. For a real linear map between finite-dimensional inner-product spaces of equal dimension, there are ordered domain and target orthonormal bases with T(v_i)=σ_i u_i for Mathlib's actual ordered singular values σ_i.
2. In standard Euclidean coordinates, every real square matrix factors as U diag(σ) Vᵀ with U,V orthogonal.
3. Without any auxiliary hypotheses or supplied factors, |tr(AᵀB)| ≤ Σ σ_i(A)σ_i(B).
4. For any real measurable radial observable φ, the integrals of φ(‖Ag‖) and φ(‖diag(σ)g‖) with respect to the standard Gaussian are equal.

The construction applies the Gram spectral theorem to T* T. Normalize T(v_i) only on the nonzero singular-value indices. These normalized vectors are orthonormal, so the finite-dimensional extension theorem fills the remaining positions. At a zero singular value the Gram identity gives T(v_i)=0, independently of the choice of completion. This includes singular and zero matrices and does not assume a simultaneous decomposition of the operands. Existing ordered-overlap and Gaussian invariance proofs consume the factors. The equality of the Gaussian radial law for rectangular maps is separate in [GramGaussian.lean](lean/GramGaussian.lean).

## Replay

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. With the pinned Mathlib libraries already on LEAN_PATH:

```bash
src=research/hardy-matrix-upper/lean
tmp=$(mktemp -d)
lean -DwarningAsError=true -o "$tmp/Alignment.olean" "$src/Alignment.lean"
export LEAN_PATH="$tmp:$LEAN_PATH"
lean -DwarningAsError=true -o "$tmp/TraceAlignment.olean" "$src/TraceAlignment.lean"
lean -DwarningAsError=true "$src/GramSVD.lean"
```

All four reported declarations compile with warnings as errors and only the standard Lean axioms. This closes the previously identified supplied-factor gap on the existing pin. The SVD and von Neumann bound themselves are classical; [ATLAS](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/LinearAlgebra/Matrix/RealSVD.lean#L215) also has an ordered real SVD on a newer pin and is not used here. The continuous spectral box estimates, the assembly of the remaining scalar certificates, and independent whole-theorem verification are not covered.
