# Trace and Gaussian alignment for supplied real SVDs

The previous [ordered overlap bridge](ORDERED-OVERLAP-LEAN.md) is now wired to the two matrix
quantities needed for the diagonal reduction of [Kovalev (6.6)](https://arxiv.org/html/2607.17373v1#S6).

* `trace_svd_overlap` computes the actual matrix trace of AᵀB as the double overlap sum.
  `trace_svd_alignment` bounds it by the ordered dot product when the four factors are
  orthogonal. `diagonal_alignment_attained` checks that the bound is attained on the diagonal.
* `stdGaussian_map_orthogonal` constructs the Euclidean linear isometric equivalence from
  a matrix and invokes rotational invariance of the standard Gaussian.
  `integral_stdGaussian_svd` shows that the expected value of any real measurable function
  of ‖AG‖ equals its diagonal counterpart, so all norm moments transfer at once.

These are checked for **supplied** orthogonal decompositions; Lean does not yet construct
an ordered SVD for an arbitrary real square matrix in this project. The polar bridge
is checked separately; assembling it with this interface and certifying the continuous
box arithmetic remain separate from these audits.

Replay using Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.
From a Lake environment with that cache available:

```bash
src="$PWD/research/hardy-matrix-upper/lean"
tmp=$(mktemp -d)
lake env lean -DwarningAsError=true -o "$tmp/Alignment.olean" "$src/Alignment.lean"
export LEAN_PATH="$tmp:${LEAN_PATH:-}"
lake env lean -DwarningAsError=true "$src/TraceAlignment.lean"
```

If Lake overrides LEAN_PATH, run the two commands inside one `lake env bash` shell
and add the temporary module directory to LEAN_PATH between invocations.
All eight printed audits in TraceAlignment use only propext, Classical.choice,
and Quot.sound. No full Lean certification or priority claim for (6.6).
