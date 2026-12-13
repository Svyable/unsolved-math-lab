# Kovalev's upper Hardy inequality in dimension six

For every pair of real 6×6 matrices A,B,

    |tr(AᵀB)|/6 ≤ H₄(A) H₁(B),

with the sphere norms of [Kovalev, (6.6)](https://arxiv.org/html/2607.17373v1#S6). The identity attains equality. The same rank compression as in the main note yields C_(n,6)=F_n/F_6<1 for n>6; thus any upper-side counterexample has both ranks at least seven. This is not a result on the separate lower inequality or the full upper conjecture.

## 1. Alignment and the scalar corner

Align nonnegative singular values by the trace inequality and normalize nonzero B to b=(1,b₂,…,b₆) in descending order. Call the normalized H₄-dual D*(b). For a normalized probe A=(1,a₂,…,a₆), set S=Σ a_i², K=S+2, N_i=a_i(S+2a_i²), and D=S²+2Σ a_i⁴. The normalized gradient B'=N/K has D*(B')^4=8D³/(216K⁴). This follows from the spherical fourth moment and the supporting functional identity for a differentiable norm. For the exact norming probe B'=B, and b_i≤a_i. For any other rational probe, componentwise domination B≤λB' gives the rigorous upper bound λD*(B') by monotonicity of this unconditional dual norm.

As in [dimension five](DIMENSION-5.md), the pointwise weighted variance identity with 0≤b_i≤1 gives

    H₁(b) ≥ sum(b)/6 + [Σ_(i<j) (b_i−b_j)²]/96.

The denominator uses 2n(n+2)=96. Substituting B'=N/K and comparing fourth powers reduces this lower bound versus D*(B') to nonnegativity of

    (16 K ΣN_i + Σ_(i<j)(N_i−N_j)²)^4 − 16·6·8^5 K^4 D³.

For 0.9≤b_i≤1 the norming probe has 0.9≤a_i≤1. Write the five successive gaps of the ordered a's as nonnegative simplex coordinates whose sum is at most 1/10. The degree-24 Bernstein coefficients on that simplex, with one slack barycentric coordinate, are nonnegative. The checker computes them by exact integer successive binomial transforms; there are 118,749 positive coefficients and six zeros out of 118,755. This covers the full scalar corner including its boundary.

## 2. Directed exact bounds on the exterior vertices

Put z_i=1−b_i² (and z₁=0). Let f_j=[t^j]Π_(i=2..6)(1−z_i t)^(−1/2). Expanding the square root and using the spherical Dirichlet moments gives

    H₁(b) = 1 − Σ_(j≥1) [2 binom(2j,j) f_j] / [4^j(2j−1)(j+1)(j+2)].

The computation rescales z_i to integers divisible by four, making each f_j numerator an integer; they are computed by 2PF'+P'F=0 where F=P^(−1/2). For the reference (1,0,0,0,0,0), the coefficient is f_j°=(5/2)_j/j!=binom(2j,j)(2j+1)(2j+3)/(3·4^j). The ratio f_j/f_j° is the j-th moment of a random convex combination of z₂,…,z₆, by the independent normalized Dirichlet weights on those five coordinates. It therefore decreases in j. The sum of the reference subtraction terms is 1−16/(15π)≤1−56/165. Termwise rounding and the reference ratio at j=37 give a lower certificate using 36 terms, including the entire omitted tail. Both this bound and the dual domination bound above are rounded outwards to integer units of 10⁻⁹. A floating point Newton step only proposes a rational probe; no floating point comparison enters the certificate.

## 3. From vertices to the whole exterior

On a depth k dyadic cube, side h=2^(−k), convexity bounds D* above by its multilinear interpolant. For H₁, the interpolation error above its graph is at most 5h²/(48m) if the smallest lower coordinate m>0. Indeed its second derivative in each free coordinate is at most E[U_i²]/m=1/(6m), giving at most h²/(48m) on that coordinate and summing over five.

For boundary cubes use the uniform estimate (5+k)h². With the first coordinate fixed at one, the one-coordinate second derivative at coordinate value s>0 is bounded by E min(1/|U₁|,1/s). The density of |U₁| is bounded by 16/(3π)<16/9; hence this derivative is bounded by (16/9)(1+log(1/s)). On any side of length h, integration against the usual one-dimensional interpolation Green kernel (integral ≤h²/8, supremum ≤h/4) gives at most (16/9)h²(1/2+log(1/h)/8). Use log 2≤3/4 and sum over five coordinates to get the stated simpler bound. The estimate extends to s=0 by continuity.

The checker excludes only cubes whose intersection with the **strict** descending chamber is empty, so any ordered boundary point follows by continuity. Every other cube is either in the checked near-scalar corner, passes at all vertices with the analytic interpolation margin, or is subdivided. The replay covered the exterior using 1,618,266 accepted cubes, depth at most six, 2,440,968 distinct sorted vertex queries, and no failed leaf. This is a covering proof, not a grid search or empirical claim.

Run `node research/hardy-matrix-upper/dimension6.mjs` (several minutes); it is also in the common proof replay. The proof uses an exact executable certificate plus the analytic geometry above, not a Lean kernel check or an independently refereed claim.
