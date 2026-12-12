# Gamma envelope and stable rank 11 for the upper Hardy bound

For real n×n matrices, write H_p(C)=(E|CU|^p)^(1/p) for uniform U on the real unit sphere. The upper inequality in [Kovalev (6.6)](https://arxiv.org/html/2607.17373v1#S6) holds if the H₁ operand B has stable rank ||B||_F²/||B||_op²≥11 in any dimension, and already for stable rank ≥10 when n≥28. This strengthens the simpler stable-rank-33 proof. It imposes no condition on A and allows zeros in B's spectrum. The general conjecture is not settled.

## 1. An exact gamma lower envelope for H₁

Let r_B=||B||_F/√n, let β_i be its squared singular values normalized to sum one, and put s_B=Σβ_i², q=1/n. (B=0 is trivial.) Define the chi-mean factor for any real k>0 by

    J(k) = Γ((k+1)/2)/(√(k/2) Γ(k/2)).

Then

    H₁(B)/r_B ≥ J(1/s_B)/J(n).

To see this, let G_i be independent standard normals and put Y=Σβ_i G_i². The Laplace transform is Π_i(1+2tβ_i)^(−1/2). The function φ(x)=log(1+x)/x, with φ(0)=1, is convex by φ(x)=∫₀¹(1+ux)^(−1)du. Jensen with weights β_i shows

    Σ_i log(1+2tβ_i) ≥ (1/s_B) log(1+2ts_B).

Thus the Laplace transform of Y is at most that of a mean-one gamma variable with shape 1/(2s_B) and scale 2s_B. Integrating 1 minus the Laplace transform against the positive square-root kernel t^(−3/2)/(2√π) proves the lower bound for E√Y, and Gaussian polar decomposition then divides by J(n). This envelope is exact at every flat nonzero spectrum (including rank deficient ones). Strict Jensen gives strictness if its positive weights are unequal.

A convenient consequence is log(H₁(B)/r_B)≥−(s_B−q)/4. Indeed for y=1/(2s), differentiation gives

    d/dy log[Γ(y+1/2)/(√y Γ(y))]
       = 1/2 ∫₀^∞ e^(−yt) tanh(t/4) dt ≤ 1/(8y²),

using the digamma difference integral and tanh(u)≤u. Chain rule gives −d/ds log J(1/s)≤1/4; integrate from q to s_B.

## 2. Norming spectrum and the small certificate

Align the singular values and let w_i be the H₄-dual norming squared singular values normalized to sum one. Set s=Σw_i², t=Σw_i³, m=max w_i, and

    M=Σ w_i(1+2w_i)²=1+4s+4t.

The gradient equation from the spherical fourth moment gives β_i=w_i(1+2w_i)²/M. Cauchy alignment is then exact: the cosine of the two normed spectra is (1+2s)/√M. In particular the dual value normalized by r_B equals

    (1+2s)/√M · [(1+2q)/(1+2s)]^(1/4).

Comparison with the gamma deficit bound proves the result whenever

    s_B−q ≤ log((1+2s)/(1+2q)) + 2 log(M/(1+2s)²).          (*)

Here is a finite 2D certificate for the stated uniform thresholds. If max β_i≤r, then m≤r because the transformation weights the largest coordinates more, and M≥m(1+2m)²/r by the largest coordinate's equation. Also M≥(1+2q)² by t≥s² and s≥q. Write

    a(q,m)=1+4(m+q)+4(m²+mq+q²),
    b(q,m,r)=max((1+2q)², m(1+2m)²/r).

The secant slope from 1 of f(y)=y(1+2qy)² is at most a(q,m) for 0≤y≤m/q. For y_i=w_i/q, use Var(f(y_i))≤E(f(y_i)−f(1))² and divide by M², noting E f(y_i)=M. This gives s_B−q≤(a/b)²(s−q). Meanwhile log((1+2s)/(1+2q))≥2(s−q)/(1+m+q) by the convexity of the derivative or Jensen on the interval [q,s]. The other log in (*) is nonnegative. Hence the inequality follows if

    (a/b)²(1+m+q)≤2.                                      (**)

For r=1/11 and n≥13 the exact checker verifies (**) on the full triangular region 0≤q≤min(m,1/13), m≤1/11. For r=1/10 and n≥28 it does the same on 0≤q≤min(m,1/28), m≤1/10. Monotonicity of the polynomial terms gives a safe upper bound on each rational rectangle: use upper corners for a and 1+m+q, and lower corners for b. No sampled numerical ratios enter. The largest certified rectangle bounds are below 1.995 and 1.993, respectively.

For n=12 with r=1/11, retain the Cauchy-cosine improvement in (*). Since w_min≥max(0,1−11m),

    t−s² = Σ_i w_i(w_i−s)² ≥ w_min n s (s−q) ≥ w_min(s−q).
    2 log(M/(1+2s)²) ≥ 8(t−s²)/M ≥ 8w_min(s−q)/(1+2m)².

Here log(1+v)≥v/(1+v) and M≤(1+2m)². Subtract this explicit gain coefficient from (a/b)² in (**). The interval checker on m∈[1/12,1/11] then gives a bound below 1.928. At n=11 stable rank 11 forces B's spectrum to be scalar, and Cauchy–Schwarz and H₄(A)≥r_A suffice. Below dimension 11 no nonzero B meets the first threshold.

Replay: `node research/hardy-matrix-upper/gamma-envelope.mjs`. It verifies 32,116 rectangles, 128 one-dimensional intervals, and 4,853 rectangles in the respective cases. The gamma comparison is analytic and applies beyond the threshold certificate. No assertion of sharpness of the stable-rank cutoffs, complete resolution, novelty, external referee or Lean verification is made.
