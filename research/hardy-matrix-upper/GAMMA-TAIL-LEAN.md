# Quantitative gamma tail: Lean-checked analytic bridge

This strengthens the gamma comparison in [the all-dimensions upper proof](ALL-DIMENSIONS.md) for [Kovalev (6.6)](https://arxiv.org/html/2607.17373v1#S6). It does not depend on the Hardy box certificate and does not kernel-check that certificate or the matrix theorem.

Let $b_i$ be finite nonnegative weights, $S=\sum b_i>0$, $\mu=\sum b_i^2/S>0$, and $B\ge\max b_i$. Write $V=\sum b_i(b_i-\mu)^2$. For every $c\ge0$,

$$
\sum_i \log(1+cb_i)\;\ge\;
\frac S\mu\log(1+c\mu)+\frac{c^3 V}{3(1+cB)^3}.
$$

At $c>0$ equality with the **uncorrected** gamma envelope holds exactly when the nonzero $b_i$ are equal. The third-order constant $1/3$ cannot be increased: at $c\downarrow0$ the log difference is $c^3 V/3+O(c^4)$ by Taylor expansion and $V=\sum b_i^3-S\mu^2$. This is sharp at zero, not a claim of sharpness at finite $c$. For example $b=(1,2)$, $B=2$, and $c=1$ yield $V=2/3$ and a strict improvement over the old bound of at least $2/243$.

**Proof move.** Put $g(z)=\int_0^1 (1+zt)^{-1}\,dt$. An exact reciprocal identity shows
$$
g(z)\ge g(x)-(z-x)\int_0^1\frac{t}{(1+xt)^2}\,dt+\frac{(z-x)^2}{3(1+M)^3}
\quad(0\le x,z\le M).
$$
The pointwise remainder before integration is $t^2(z-x)^2/[(1+xt)^2(1+zt)]$. Average with weights $b_i/S$, $z_i=cb_i$, $x=c\mu$, and $M=cB$. The linear term vanishes. Multiply by $cS$ and use $z g(z)=\log(1+z)$, including $z=0$. This argument does not differentiate under the integral.

**Transfer beyond Hardy (mathematical corollary, not yet Lean).** For independent unit-scale gamma variables $G_i$ of any common shape $\alpha>0$, the weighted sum $X=\sum b_iG_i$ and the gamma variable $Y$ with shape $\alpha S/\mu$ and scale $\mu$ have identical means and variances. Their Laplace transforms satisfy $L_X(c)\le L_Y(c)\exp[-\alpha c^3V/(3(1+cB)^3)]$. Therefore $\mathbb E X^p\ge\mathbb E Y^p$ for every $0<p<1$, strictly for unequal positive weights, by integrating $1-L(c)$ against $p\,c^{-1-p}/\Gamma(1-p)$. Adding the same independent nonnegative summand with finite $p$-moment to both preserves the comparison by multiplication of Laplace transforms. Matched gamma approximations are classical; no priority claim is made here.

## From Laplace transforms to Hardy’s half-moment (new Lean replay)

[FractionalMoment.lean](lean/FractionalMoment.lean) proves the scalar identity
$
\int_0^\infty (1-e^{-xt})t^{-p-1}\,dt = \frac{\Gamma(1-p)}{p}x^p
\qquad(x\ge0,\;0<p<1)
$
with integrability and both boundary terms checked. Tonelli then turns an ordering of two Laplace transforms into the reverse ordering of all their fractional moments. The probability spaces may differ, and the general result uses extended nonnegative moments so it does not assume finiteness. The square-root corollary is stated for usual real expectations with integrability. The separate $t=u^2$ change of variables also certifies the scalar kernel and constant used by the directed Hardy quadrature:
$
\int_0^\infty\frac{1-e^{-xu^2}}{u^2}\,du=\sqrt\pi\,\sqrt x.
$

[GammaLaplace.lean](lean/GammaLaplace.lean) proves the needed transforms for a gamma law (using the rate parameter), a squared standard Gaussian, and a weighted sum of independent squared Gaussians on a finite product space. Finite-product factorization follows by Mathlib's Fubini theorem. These results check the inputs on both sides and the abstract moment transfer separately. The remaining package step is to instantiate the transfer with the pinned spike plus matched gamma tail; the dual comparison and box certificate remain outside Lean.

## Replay

[Lean source](lean/GammaTail.lean). From a Lake project with Mathlib built, run

```sh
lake env lean -DwarningAsError=true /path/to/unsolved-math-lab/research/hardy-matrix-upper/lean/GammaTail.lean
lake env lean -DwarningAsError=true /path/to/unsolved-math-lab/research/hardy-matrix-upper/lean/FractionalMoment.lean
lake env lean -DwarningAsError=true /path/to/unsolved-math-lab/research/hardy-matrix-upper/lean/GammaLaplace.lean
```

Locally replayed with Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The audit lines report only `propext`, `Classical.choice`, and `Quot.sound`. No hosted Lean CI or independent referee review is claimed.
