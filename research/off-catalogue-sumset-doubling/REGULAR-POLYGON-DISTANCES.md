# Erdős's regular polygons and the order of planar distinct distances

In [Erdős’s 1988 survey, pp. 33–34](https://www.renyi.hu/~p_erdos/1988-32.pdf#page=2), the conjectural exclusion of regular pentagons and presence of equilateral triangles concern **exact minimizers**. The construction below shows that neither assertion follows from achieving the standard upper-bound order for the minimum. It says nothing about exact optimizers.

**Written result.** For each fixed \(m\ge3\) and every \(N\ge m\) there are \(N\) planar points containing a regular \(m\)-gon with \(O_m(N/\sqrt{\log N})\) distinct distances. For \(m=5\) the construction contains no equilateral triangle and is not contained in an ordinary rank-two Euclidean lattice if it retains the power basis.

Let \(F=\mathbb Q(\zeta_m)\) be the CM field of degree \(2d\), \(K=F^+\), and use a size-\(L\) coefficient box in the power basis of \(\mathbb Z[\zeta_m]\), in a fixed complex embedding. There are \(\asymp L^{2d}\) points. For each nonzero difference \(z\), its squared length is \(b=z\bar z\in\mathcal O_K\) and each real conjugate is positive and at most \(CL^2\). Any prime ideal of \(K\) inert in \(F/K\) has even valuation in \((b)\), because this is the principal ideal norm from \(F\).

Let \(f(n)\) count ideals of \(K\) of norm \(n\) satisfying these parity restrictions. This is multiplicative with \(f(p^j)\ll_m(j+1)^d\). At rational primes not dividing \(m\), \(f(p)=d\) for \(p\equiv1\bmod m\) and vanishes otherwise: a residue \(-1\bmod m\) gives degree one in \(K\) but is inert in \(F/K\); other residues give larger norm degrees. By the Euler product and [Mertens in arithmetic progressions](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf), \(\sum_{n\le X}f(n)/n\ll\sqrt{\log X}\). Expand \(\log n\) by its exact prime-power divisors and use multiplicativity to bound
\[
\sum_{n\le X} f(n)\log n \ \le\ \sum_{a\le X}f(a)\sum_{p^j\le X/a} f(p^j)j\log p
\ \ll\ X\sum_{a\le X}f(a)/a.
\]
The inner bound is \(O_m(X/a)\) by Chebyshev for \(j=1\) and the polynomial exponent bound for higher prime powers. Split off \(n\le\sqrt X\) to deduce \(\sum_{n\le X}f(n)\ll X/\sqrt{\log X}\).

Now set \(X=(CL^2)^d\). For an ideal whose norm is in \((X2^{-j-1},X2^{-j}]\), each real conjugate of a permissible generator lies between \(CL^2/2^{j+1}\) and \(CL^2\). Ratios of positive generators are in the unit-log lattice. There are at most \(O_m((j+1)^{d-1})\) generators in the resulting log box. For \(j\le(\log_2 X)/2\), the ideal-counting bound and summability of \(2^{-j}(j+1)^{d-1}\) give \(O(X/\sqrt{\log X})\). For the remaining shells the crude ideal bound gives \(O(\sqrt X(\log X)^{d-1})\). Hence the number of squared lengths is of the desired order. Take a subset of size \(N\) containing the roots of unity, with \(L\asymp_m N^{1/(2d)}\). For \(m=5\), an equilateral triangle would give a ratio \(e^{\pm\pi i/3}\in\mathbb Q(\zeta_5)\), impossible since its unique quadratic subfield is real. The power basis, together with zero, has rational affine rank four, also excluding containment in a rank-two lattice.

No exact minimizer conclusion, priority claim or Lean verification. The historical printed conjecture is off the numbered catalogue; searches did not surface an exact Lean statement or PR, but GitHub API capacity was limited.
