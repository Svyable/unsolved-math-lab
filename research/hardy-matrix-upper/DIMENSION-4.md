# Kovalev’s upper Hardy inequality in dimension four

For every pair of real \(4\times4\) matrices \(A,B\),
\[
   |\operatorname{tr}(A^\top B)|/4\le H_4(A)H_1(B),
   \qquad H_p(A)=({\mathbb E}|AU|^p)^{1/p},
\]
with \(U\) uniform on \(S^3\). The constant is sharp by \(A=B=I\).
Together with the previously proved [dimension-three case](DIMENSION-3.md)
and [rank compression](README.md), this proves that any counterexample
to [Kovalev (6.6)](https://arxiv.org/html/2607.17373v1#S6) must have rank
at least five on both sides. In dimension \(n>4\) the exact sharp
constant for smaller rank at most four is \(F_n/F_4<1\).
This does not prove the higher-dimensional full-rank cases or address
[Davis's disproof of the separate lower inequality](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/).

The proof consists of a continuous reduction with exact finite integer
certificates. Run `node research/hardy-matrix-upper/dimension4.mjs` from the repo root (no packages needed).
It is not a Lean kernel check or an externally reviewed proof.

## 1. Dual gradient and scalar simplex

Align the nonnegative singular values using von Neumann's trace
inequality, exclude the zero matrix case, and normalize
\(B=(1,b_2,b_3,b_4)\) with \(1\ge b_2\ge b_3\ge b_4\ge0\). Denote
the dual of the diagonal \(H_4\) norm under \(A\cdot B/4\) by \(d(B)\).
It is convex and, on nonnegative vectors, coordinatewise monotone.

For a probe \(A=(1,x_2,x_3,x_4)\), let \(S=\sum x_i^2\) (including
\(x_1=1\)), \(K=S+2\), \(N_i=x_i(S+2x_i^2)\), and
\(D=S^2+2\sum x_i^4\). Then \(G=(N_i/K)_i\) is proportional to the
gradient of \(H_4\) at \(A\), and
\[
 H_4(A)^4=D/24,\qquad d(G)^4=3D^3/(32K^4).
\]
A componentwise inequality \(B\le rG\) gives the rigorous upper bound
\(d(B)\le r d(G)\), regardless of how the probe is selected.

The weighted RMS-minus-mean identity, with
\(\mathbb E(U_i^2U_j^2)=1/24\) for \(i\ne j\), gives
\[
 H_1(B)\ge \tfrac14\sum b_i +\tfrac1{48}\sum_{i<j}(b_i-b_j)^2.
\]
Indeed the pointwise denominator in the difference is at most two
when all \(b_i\le1\). At \(B=G\) the lower bound is \(T/(48K^2)\), with
\(T=12K\sum N_i+\sum_{i<j}(N_i-N_j)^2\). It suffices to show
\[
 P=T^4-497664\,K^4D^3\ge0.
\]
Write \(x_2=1-u,\ x_3=1-u-v,\ x_4=1-u-v-w\). For \(u,v,w\ge0\)
and \(u+v+w\le1/12\) the program proves \(P\ge0\): after scaling the
coordinates by 12, all its degree-24 coefficients in the simplex
Bernstein basis are nonnegative (2,921 positive and four zero).
For a power monomial with indices \((i,j,k)\), the coefficient at
\((X,Y,Z)\) in degree \(d\) is
\(\binom Xi\binom Yj\binom Zk/
[\binom di\binom{d-i}j\binom{d-i-j}k]\), by the multinomial factorial
moment identity. The replay clears denominators with \(d!\).

If \(b_4\ge11/12\), take a dual optimizer \(A\) with nonnegative,
ordered entries and rescale its largest entry to one. Compactness
gives an optimizer, and differentiability and the multiplier
equation give \(B=G\) (the largest entries are normalized).
Since \(G_i\le x_i\), the optimizer belongs to the above simplex.
Thus the certificate covers the entire scalar corner.

## 2. Exact integral bounds

Put \(a_i=1-b_i^2\) for the three smaller coordinates. Define
\[
 F(z)=\prod_{i=2}^4 (1-a_i z)^{-1/2}=\sum_{j\ge0} f_j z^j.
\]
The sphere's squared coordinates have Dirichlet parameters \(1/2\).
The generating function, by binomial expansion and Dirichlet
moments, gives \(\mathbb E(\sum_{i=2}^4 a_i U_i^2)^j=f_j/(j+1)\).
The binomial series for the square root has nonnegative subtracted
terms, so
\[
 H_1(B)=1-\sum_{j\ge1} \frac{\binom{2j}j f_j}
                            {4^j(2j-1)(j+1)}.
\]
Let \(f_j^\circ=(3/2)_j/j!\) be the case when all \(a_i=1\).
The quotient \(f_j/f_j^\circ\) is the \(j\)-th moment of
\(\sum_{i=2}^4 a_i V_i^2\) on \(S^2\) and decreases with \(j\).
This bounds the tail after \(m\) by \(f_{m+1}/f_{m+1}^\circ\) times
the exact tail for all \(a_i=1\). That latter sum totals
\(1-\mathbb E|U_1|=1-4/(3\pi)\) before truncation. The program uses
\(\pi<22/7\), following by integrating
\(x^4(1-x)^4/(1+x^2)\) on \([0,1]\), which equals \(22/7-\pi>0\).
The resulting tail bound rounds outward.

For rational coordinates of denominator \(d_0\), the replay uses
integer coefficients of \(F(4d_0^2 z)\). If
\(P_0(z)=\prod(1-4d_0^2 a_i z)\), these satisfy
\(2P_0 F'_{\rm scaled}+P_0'F_{\rm scaled}=0\). Integer division is
checked at every step. The final lower bound for \(H_1\) uses 24 terms
with all subtractions rounded up at scale \(10^9\).
For the dual upper bound, rational probes come from integer bisection
on the cubic gradient equations. Convergence is not presumed;
every probe is certified separately by the componentwise domination
test of Section 1 and upward rounding of its fourth root.

## 3. From vertices to the continuous exterior

Multilinear interpolation \(I\) on a cube of side \(h\) satisfies
\(d\le Id\) by convexity. There are two bounds on its error for \(H_1\).
If all three lesser coordinates are at least \(m_0>0\) in the cube,
\(|BU|\ge m_0\). Each one-coordinate second derivative of the
expected norm is at most \(\mathbb E(U_i^2)/m_0=1/(4m_0)\). The
three successive line interpolations therefore give
\(I H_1-H_1\le3h^2/(32m_0)\).

A second bound also works at zero. For fixed \(U\), the one-coordinate
chord gap is at most \(h/2\) by the 1-Lipschitz bound. When
\(|U_1|>h\), the bound is \(h^2/(8|U_1|)\) from the second derivative.
The density of \(|U_1|\) is at most \(4/\pi<4/3\).
Thus, summing the error for three coordinates,
\(I H_1-H_1\le h^2(2+\log(1/h)/2)\).
At dyadic size \(h=2^{-k}\) use the rational cap \(h^2(2+k/2)\).
Both estimates extend to the cube boundary by continuity.

A cube passes if all eight verified vertex gaps exceed or equal the
lesser of these error bounds, which proves \(H_1\ge d\) on the entire
cube. Otherwise bisect in all coordinates. Skip cubes with no
interior in the ordered region and apply Section 1 in the scalar
corner. With 24 series terms the replay covers the rest with 4,183
certified cubes and 5,389 distinct vertices, at depth at most six.
Repeating with 48 terms independently gives coverage with 2,994
cubes and 3,781 vertices. This is a covering proof, not an
inference from sampled matrices. The [dimension-five follow-up](DIMENSION-5.md)
uses a higher-dimensional version of the same covering argument.
