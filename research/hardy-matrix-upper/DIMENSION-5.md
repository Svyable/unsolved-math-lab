# Kovalev’s upper Hardy inequality in dimension five

For all real \(5\times5\) matrices \(A,B\),
\[
 \frac1{5}|\operatorname{tr}(A^\top B)| \le H_4(A)H_1(B),
 \qquad H_p(A)=({\mathbb E}|AU|^p)^{1/p},\quad U\sim\mathrm{Unif}(S^4).
\]
The identity matrices attain equality. [Rank compression](README.md)
then gives the exact restricted constant \(F_n/F_5<1\) in every
dimension \(n>5\) when at least one rank is at most five. Any
counterexample to [Kovalev (6.6)](https://arxiv.org/html/2607.17373v1#S6)
therefore needs rank at least **six on both sides**. This does not
settle the full higher-dimensional inequality. The [Davis
counterexample](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/)
addresses the different lower inequality.

Run `node research/hardy-matrix-upper/dimension5.mjs` from the repository root. The continuous proof combines
the following analytic bounds with an exact integer covering
certificate. It is not a Lean kernel check or an externally
refereed result.

## 1. Reduction and the scalar corner

Align the singular values and normalize \(B=(1,b_2,\ldots,b_5)\),
with \(1\ge b_2\ge\cdots\ge b_5\ge0\); zero input matrices are
immediate. Write \(d(B)\) for the dual norm to the diagonal \(H_4\)
under the pairing \(A\cdot B/5\). As in [dimension four](DIMENSION-4.md),
for a probe \(A=(1,x_2,\ldots,x_5)\), set
\[
 S=\sum_i x_i^2,\quad K=S+2,\quad N_i=x_i(S+2x_i^2),\quad
 D=S^2+2\sum_i x_i^4,\quad G_i=N_i/K,
\]
including \(x_1=1\). Then \(H_4(A)^4=D/35\) and
\(d(G)^4=7D^3/(125K^4)\). The diagonal dual is monotone on
nonnegative coordinates, so any probe and any \(B\le rG\) give
\(d(B)\le r d(G)\).

The weighted RMS-minus-mean identity gives the lower bound
\[
 H_1(B)\ge \tfrac15\sum_i b_i+\tfrac1{70}\sum_{i<j}(b_i-b_j)^2.
\]
Indeed the difference is weighted variance divided by a
denominator at most two, and
\({\mathbb E}U_i^2U_j^2=1/35\) for \(i\ne j\).
At \(B=G\), the comparison with \(d(G)\) reduces to
\[
 (14K\textstyle\sum N_i+\sum_{i<j}(N_i-N_j)^2)^4
       -1344560\,K^4D^3\ge0.
\]
For the normalized ordered probe coordinates, express successive
gaps by \(x_{i+1}=x_i-u_i\), \(u_i\ge0\) for \(1\le i\le4\). This
polynomial has total degree 24. On \(\sum_i u_i\le1/10\) the
verifier checks every coefficient in the simplex Bernstein basis
after scaling by 10: 20,470 are positive and five zero. The
conversion for a monomial with exponent vector \(\alpha\) has
coefficient \(\prod_i\binom{\beta_i}{\alpha_i}/\binom{24}
{\alpha_1,\ldots,\alpha_4,24-|\alpha|}\) at index \(\beta\);
it follows from the multinomial factorial moment identity.
The integer replay clears the denominator with \(24!\) and
applies the four binomial transforms successively.

For \(b_5\ge9/10\), an ordered nonnegative dual optimizer \(A\)
exists by compactness and can be rescaled to \(x_1=1\). The
gradient equation gives \(B=G\), and \(G_i\le x_i\) ensures
\(x_5\ge9/10\). The entire scalar corner follows.

## 2. Exact integral bounds on the rest

Let \(a_i=1-b_i^2\) for \(2\le i\le5\), and \(f_j\) be the
coefficient of \(z^j\) in \(F(z)=\prod_{i=2}^5(1-a_i z)^{-1/2}\).
The spherical squared-coordinate Dirichlet moments give
\[
 {\mathbb E}(\textstyle\sum_{i=2}^5a_i U_i^2)^j
       =j!f_j/(5/2)_j.
\]
Using the square-root binomial expansion, with nonnegative
subtracted terms, gives
\[
 H_1(B)=1-\sum_{j\ge1} w_j f_j,\qquad
 w_j=\frac{\binom{2j}{j}j!}{4^j(2j-1)(5/2)_j}.
\]
For \(a_i=1\) for all four indices, \(f_j=j+1\), and the
complete subtracted sum equals \(1-\mathbb E|U_1|=5/8\).
In fact \(|U_1|\) has density \(\tfrac32(1-u^2)\) on
\([0,1]\), so its expectation is \(3/8\).
For general \(a_i\), \(f_j/(j+1)\) is a moment of a variable
in \([0,1]\), by the Dirichlet moments on \(S^3\). It decreases
with \(j\). Hence the tail after index \(m\) is at most
\[
 \frac{f_{m+1}}{m+2}\left(\frac58-\sum_{j=1}^{m}w_j(j+1)\right).
\]
The generating coefficients are evaluated in integer scale by
differentiating \(F\): with \(P(z)=\prod(1-a_i z)\), the
identity is \(2PF'+P'F=0\), also valid for the rescaled series
and product. Every subtraction is rounded upward, giving a
rigorous lower bound including the rank-deficient boundary.
The dual upper bound uses the exact gradient-probe formula
above with rational probes; the iterative probe selection
does not need any convergence theorem.

## 3. Continuous covering certificate

As in dimension four, the multilinear interpolant \(I\) of a
dyadic cube satisfies \(d\le Id\) by convexity. If every
variable coordinate in the cube is at least \(m_0>0\),
the one-coordinate curvature bound is \(1/(5m_0)\);
summing four one-dimensional chord errors gives
\[
 I H_1-H_1\le h^2/(10m_0)
\]
for side length \(h\). A second bound also applies when
some coordinates vanish. For fixed \(U\) with \(|U_1|\le h\)
the chord error is at most \(h/2\) by the Lipschitz bound;
with \(|U_1|>h\) it is at most \(h^2/(8|U_1|)\) by curvature.
Integrate with density bounded by \(3/2\) and sum the four axes:
\[
 I H_1-H_1\le h^2(3+\tfrac34\log(1/h))\le h^2(3+3k/4)
       \quad\text{for } h=2^{-k}.
\]
In a cube every vertex gap \(H_1-d\) is lower-bounded with exact
integers. If all exceed or equal the lesser interpolation error
bound, this certifies the **whole cube**. Otherwise bisect all
coordinates. Permutation symmetry reduces the domain to ordered
coordinates; skipped cells either lie in the scalar corner from
Section 1 or have no interior in the ordered region. Boundaries
follow by continuity. The 36-term replay needs 81,571 certified
cubes, 120,049 distinct vertex bounds, and depth at most six.
No sign or coverage decision depends on floating-point quadrature.

A second run with 52 terms also certifies complete coverage, with
75,915 cubes and 112,229 distinct vertex bounds.
