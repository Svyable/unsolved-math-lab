# Two-harmonic signed-convolution obstruction

Base: e4ad9767586e0a1c5b96273dcbd4070954c226b5, draft #120.
Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
The result is a lower-constant variant for inclusion-maximal **strong** integer Sidon sets, not the upper-existence problem.

## Exact theorem

For every N >= 2 and every inclusion-maximal strong Sidon A contained in [1,N], m = |A|,

    35 (N - 2 m^2) < 17 max(2 N, m^3).

Here subtraction and the inequality are over rationals. This strengthens the finite theorem in #120 (coefficient 2400/1199 in the written liminf consequence). The asymptotic implication, on any bounded m^3/N subsequence, is

    liminf M(N)^3 / N >= 35/17 = 2.058823529...

It is a written limit argument, not an exported Lean limit statement.

## Mechanism: harmonic fingerprint

For a finitely supported rational probability law mu on the rational line, let z = exp(i t X), u = |E z|, v = |E z^2|. Then

    |E z^2 - (E z)^2| <= E |z-E z|^2 = 1-u^2,

by the triangle inequality and expansion of the centered square. Hence v >= 2u^2-1. This is a two-harmonic positivity constraint on any actual probability distribution; it is not an independently fitted pair of Fourier coefficients.

Let Y=X1+X2-X3 be the actual signed iid product law. At each frequency the characteristic function equals phi(t)^2 conj(phi(t)), so its absolute value is u^3. The finite reference law U_N is uniform on {1/N,...,1}. For z0=exp(i pi/N), z0^N=-1 and the first grid harmonic is the geometric series:

    |E exp(i pi U_N)| = 2/(N |z0-1|) >= 2/pi > 125/216 + 2/35.

The final strict rational inequality uses pi < 3.1416. The second grid harmonic is exactly zero for N>=2 (nontrivial N-th root of unity, finite geometric sum). These statements hold on the common support, including the zero-mass atoms of either law.

If TV(Y,U_N)<=1/35 (half-L1 normalization), then every unit-circle character expectation differs by at most 2/35. The first harmonic forces u>5/6. The positivity constraint forces v>7/18. But the second harmonic then has magnitude v^3>(7/18)^3>2/35, contradicting its zero reference value. Hence TV>1/35. No source support condition or limiting approximation is needed; the source is a finite rational probability law.

## Actual maximality adapter

Unchanged #120 definitions and coverage theorems are imported. Except at at most 2m^2 positions, each point x in [1,N] has at least two ordered representations x=b+c-a from A. The exact signed product law has mass >=2/m^3 at each such grid atom. The uniform law has mass >=1/N. Their overlap is therefore at least 2(N-2m^2)/max(2N,m^3). Combine with overlap=1-TV and TV>1/35. All these steps are in the exported theorem, not hypotheses on a surrogate distribution.

## Hypothesis ledger / controls

- Actual finite pushforward, independent product and identical marginals, nonnegative normalized weights, half-L1 TV, exact grid and N>=2 are retained. Strong Sidon maximality enters only via the previous verified arithmetic coverage.
- Independence cannot be removed: X1=X2=X3=U_N gives Y=U_N. Identical marginal law cannot be removed: take independent X1=U_N and X2=X3=0. N=1 is a point-mass boundary. These are exact computational controls; they do not claim converse of the harmonic inequality.
- The two-harmonic constraint is classical unit-circle moment positivity (a small Toeplitz positivity consequence). The specific maximal-Sidon application and stronger constant were derived here, but literature priority is unestablished. A bounded search located the elementary counting bound and the separate registered upper construction, not this exact application. No external proof text copied.
- The reference upper-existence result is Howe, Huffman, Kohlmeyer and Kruer, "Small maximal integer Sidon sets by finite phase colorings", https://hexagonmath.org/2611.00767v1 ; registry PALOMAR-2026-12-09-000019. Our theorem is a different lower-constant question, not a new resolution of that upper-existence result.
- Next method: use a hierarchy of positive-semidefinite Toeplitz constraints on the root harmonic fingerprint, with rigorously enclosed grid coefficients, to optimize the TV gap. The present proof uses exactly two harmonics and a one-line scalar separation; no semidefinite solver is part of its certification.

## Reproduction

In research/erdos156-signed-triple, with the committed lean-toolchain and lake-manifest.json:

    lake exe cache get Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.Analysis.SpecialFunctions.Complex.Log Mathlib.Analysis.Real.Pi.Bounds Mathlib.Algebra.Ring.GeomSum
    lake build FourierCore FourierGap FourierSidon
    lake env lean -DwarningAsError=true FourierAudit.lean | tee fourier-audit.log
    python3 audit_fourier.py fourier-audit.log
    python3 check_fourier.py
    python3 -O check_fourier.py

The parent project and proof sources are unchanged except registering the three new opt-in library targets; default targets are unchanged. Dedicated CI is separate from local compilation. No merge, upstream action or submission.
