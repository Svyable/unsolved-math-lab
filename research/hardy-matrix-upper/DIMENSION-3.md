# Kovalev’s upper Hardy inequality in dimension three

**Proposition.** For all real 3-by-3 matrices,
\[
 \tfrac13|\operatorname{tr}(A^T B)|\le H_4(A)H_1(B).
\]
The constant 1 is sharp, as shown by the identity matrices. By the exact
rank-compression formula in the [main note](README.md), for every
dimension \(n>3\) the sharp constant on pairs with smaller rank at most
three is \(F_n/F_3<1\). Thus any counterexample to [Kovalev (6.6)](https://arxiv.org/html/2607.17373v1#S6)
would need both ranks at least four. This does not resolve \(n\ge4\) in
full. The [Davis counterexamples](https://itsdavis.com/solved-conjectures/results/kovalev-hardy-duality/proof/)
address the other direction in the original two-sided proposal.

The proof uses standard reductions and an exact integer certificate
covering the entire continuous parameter domain. It is not a Lean theorem
or an externally refereed result.

## 1. Reduction and dual upper bound

Apply von Neumann's trace inequality to align the nonnegative singular
values. Exclude zero matrices, then scale B to (1,b,c), 1≥b≥c≥0. For an
arbitrary nonnegative vector B with largest coordinate 1, write d(B)
for the dual of H4 under the normalized trace pairing, i.e. the maximum
of (A·B)/(3 H4(A)) over nonzero diagonal A. This is a convex function of
B, monotone coordinatewise on the nonnegative orthant. The maximum can
be taken over A≥0, ordered like B.

For a probe A=(1,x,y), 1≥x,y≥0, set

    S = 1+x²+y²,     K = S+2,     D = S²+2(1+x⁴+y⁴),
    N = x(S+2x²),    M = y(S+2y²),       G = (1,N/K,M/K).

The spherical fourth moment gives H4(A)^4=D/15. Its gradient is
proportional to G. Thus norm convexity gives
d(G)^4=5D³/(27K⁴), with equality attained at A. In particular, if
B≤rG coordinatewise then d(B)≤r d(G). This upper bound is valid for
**any** probe, independent of how it is chosen. The replay chooses
rational probes via fixed-point iteration, by integer bisection for
each cubic coordinate equation, then certifies the upper bound using
exact fourth powers. No convergence or exact optimization assumption
is needed for those endpoint bounds.

## 2. The scalar corner

Write W_i=U_i² for U uniform on the 2-sphere. For any B=(1,b,c), all
entries in [0,1], the difference between the weighted RMS and weighted
mean equals the weighted variance divided by RMS plus mean.
That denominator is at most 2, so (also at zero by continuity)

    H1(B) ≥ (1+b+c)/3 + [(1−b)²+(1−c)²+(b−c)²]/30.

Here E W_i W_j=1/15 for distinct indices. For G above, write the right
side as T/(30 K²), where

    T = 10K(K+N+M) + (K−N)² + (K−M)² + (N−M)².

It suffices to show P=T⁴−150000 K⁴D³≥0. Order x≥y, write x=1−u,
y=1−u−v, and set u,v≥0 and u+v≤1/16. After u=p/16, v=q/16,
the degree-24 triangular Bernstein coefficients of P on p,q≥0,
p+q≤1 are all nonnegative. The replay evaluates their exact signs:
three zeros (degrees of the indices 0 and 1) and 322 positives. For a
power monomial p^i q^j in total degree d, its coefficient at index
(k,l) is binom(k,i) binom(l,j) / [binom(d,i) binom(d−i,j)];
this follows by expanding the multinomial basis and its factorial
moments. This accounts for the conversion implemented in the replay.

Now for B with c≥15/16, take an actual dual optimizer A, rescaled to
largest coordinate 1. It exists by compactness and is nonnegative and
ordered by rearrangement. Differentiability of the norm and the
Lagrange multiplier equation give B=G (the largest entries are
normalized). Since G_i≤A_i, the optimizer has y≥c≥15/16 and hence lies
in the certified triangular corner. This proves the inequality there.

## 3. Certified lower value of H1 at a grid point

For B=(1,b,c), put a=1−b² and e=1−c². Write
Z=(1−U_1²)(a cos²θ+e sin²θ), with independent uniform azimuth θ and
uniform U_1 on [−1,1]. Expand sqrt(1−Z) using its binomial series,
whose subtracted terms are nonnegative even at Z=1. Set
f_j=E_θ(a cos²θ+e sin²θ)^j. The beta moment
E(1−U_1²)^j=4^j(j!)²/(2j+1)! yields the convenient identity

    H1(B) = 1 − Σ_{j≥1} f_j/(4j²−1).

The angular generating function is
Σ f_j z^j=((1−az)(1−ez))^(−1/2), obtained by integrating
1/(1−z(a cos²θ+e sin²θ)) with tan θ on a quadrant. Logarithmic
differentiation yields

    (j+1) f_{j+1} = (j+1/2)(a+e) f_j − j a e f_{j−1},

starting with f_0=1 and f_{−1}=0. If a=A/L and e=E/L, then
(4L)^j f_j is integral (also by the binomial expansion); the replay
checks exact division. Since 0≤a,e≤1, f_j decreases. The omitted sum
after index m is at most f_{m+1}/[2(2m+1)] by telescoping. Rounding every
subtracted term and the tail upward at scale 10⁹ gives a rigorous
lower bound, even when one or both smaller singular values vanish.

## 4. From grid bounds to the entire remaining triangle

On a square of side h, let I denote bilinear interpolation of the
four vertex values. Convexity gives d≤Id. For H1, initially interpolate
in one coordinate on a segment of length h. At fixed U, the integrand
norm is 1-Lipschitz in that coordinate, so the chord error is at most
h/2. If |U_1|>h, the integrand’s second derivative is at most
1/|U_1| (the first coordinate of B is fixed at 1), so chord error is
at most h²/(8|U_1|). Integrating using uniform |U_1| gives an error
at most h²/2 + h² log(1/h)/8. Applying the same estimate in the second
coordinate, using that interpolation is a positive weighted average,
proves

    I H1 − H1 ≤ h²[1+log(1/h)/4] ≤ (4+k)/(4·4^k),  h=2^(−k).

Therefore if all four verified vertex gaps exceed or equal the latter
rational bound, H1≥d on the **whole square**, including points off
grid. Bisect failing squares into four. Skip squares with no interior
in the ordered triangle; their boundary points follow by continuity.
Use Section 2 for the top square [15/16,1]². The exact replay checks
coverage of every other point of the triangle with 3,596 passing
squares, 3,735 distinct symmetric vertex evaluations, and depth at
most nine. Replays with series cutoffs 32 and 128 also completed
coverage (3,677 and 3,577 passing squares respectively).

## Replay and scope

Run `node dimension3.mjs`. All decisive evaluations use integer arithmetic.
The interpolation error and Bernstein positivity argument are why
this is a proof over real inputs, not a finite sampling result.
A counterexample in any dimension now requires both matrices to
have at least four positive singular values. The first unresolved
dimension is four, where the normalized singular-value problem has
three coordinates instead of two.
