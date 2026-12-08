# Erdős #1115 follow-up: what a spiral wall costs

The original question was settled by [Gol'dberg and Eremenko](https://www.mathnet.ru/php/archive.phtml?jrnid=sm&option_lang=eng&paperid=2401&wshow=paper); [Svyable #3](https://github.com/Svyable/erdos-1115/pull/3) reports its Lean port. This written bound concerns the quantitative construction question in [Svyable #6](https://github.com/Svyable/erdos-1115/pull/6). No new solution, priority claim or Lean check.

Let \(A(r)=\log(M_f(r)/\varepsilon)\), where \(M_f\) is the maximum modulus. Suppose \(A(2R)>0\) and \(|f|\le\varepsilon\) on the original Archimedean wall \(Rr\exp(2\pi i k(r-2))\), \(2\le r\le3,\ k\ge3\). Put \(q=2\sqrt2 e^{-\pi}\), \(N=\lfloor\pi k(k-2)/2\rfloor\). Then
\[
A(3R)\ge q^{-N}A(2R).
\]

In \(z=2R e^{x+iy}\) the slit annulus is \(g(x)<y<g(x)+2\pi\), where \(g(x)=4\pi k(e^x-1)\), \(0<x<\log(3/2)\). Its slope satisfies \(g'\ge a=4\pi k\). At a horizontal slab of half-height \(h=2/k\) contained between levels \(2\pi\) and \(2\pi k\), the horizontal span of the channel is at most \((2\pi+2h)/a\le 1/k\), by the Lipschitz inverse bound. Fit it inside a rectangle of width \(W=1/k\). The positive part of the normalized subharmonic log-modulus \(U=\log(|f|/\varepsilon)/A(3R)\) has supremum \(m(y)\le1\) on level \(y\). Its actual channel sides are bounded above by zero. On the enclosing rectangle, with horizontal center \(x_c\), the harmonic function
\[
\sqrt2 \cos(\pi(x-x_c)/(2W))
  \left[e^{-\pi(y-y_-)/(2W)}+e^{-\pi(y_+-y)/(2W)}\right]
\]
is nonnegative and at least one at the horizontal ends. Multiply by the larger neighboring supremum, then compare on the actual channel intersection to obtain \(m(y)\le q\max(m(y-h),m(y+h))\). The same conclusion holds if the neighboring supremum is zero by the maximum principle.

On the circle with \(g(x)=\pi k\), every lifted point has distance at least \(\pi(k-2)\) from the two terminal levels. Iterate on a centered ladder of \(2N+1\) levels. At any positive interior node a maximizing choice of neighbor strictly increases \(m\); hence it cannot cycle before reaching the ladder endpoint, which takes at least \(N\) hops. Thus \(m\le q^N\) on that circle. Its maximum is at least \(M_f(2R)\), proving the ratio.

For a polynomial with \(p(0)=1\) and \(\varepsilon<1\), the reversed-polynomial maximum principle gives \(M_p(3R)/M_p(2R)\le(3/2)^{\deg p}\). Its degree is consequently at least \((q^{-N}-1)\log(1/\varepsilon)/\log(3/2)\). Across disjoint annuli with the same \(\varepsilon\), the amplification factors multiply by monotonicity, charging order \(\sum_j k_j^2\) against \(\log(A(r)/A(r_0))\). This rules out exceeding that budget with these fixed-ratio walls, not with arbitrary barrier geometries.
