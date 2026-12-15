# Renormalized difference-defect measure: all-scale autocorrelation bridge

Date 2026-12-10. New working definitions, conditional written bridge proof, exact finite replay. Not Lean-certified or independently reviewed. No improved Sidon bound, contradiction, or novelty claim. Inspired by the definition-first strategy publicly described by Alpöge, not by any unpublished definition or claimed proof of his.

## 1. The objects

Assume actual integer Sidon sets A_N in [1,N] saturate the current coefficient:
k=sqrt(N)+(2sqrt(2)/3+o(1))N^(1/4). Set M=floor(sqrt(2)N^(3/4)), L=(N-1)/M, Q=||w||² in the pinned Umaru smoothing proof, and p=kM/Q. Write lambda for Lebesgue measure, tilde for reflection at zero, and convolution as *.

Define the physical mark measure mu_N = p^(-1) sum_(a in A_N) delta_((a-1)/M).

Define the symmetric renormalized difference-defect measure

    D_N = p^(-2) sum_(0<|d|<N, |d| not in Delta(A_N)) delta_(d/M).

It is nonnegative. Its companion is the renormalized pair autocorrelation mu_N*tilde(mu_N) - L lambda, a signed locally finite measure. Here L is the full bulk pair density, not a local mean. The new definition keeps arithmetic uniqueness and spatial geometry in the same object.

Let nu=(1/2)dU on [0,infty), with U the uniform renewal function in Umaru's pinned proof (https://github.com/hhmm-umr/finite-sidon-upper-bound/tree/d0fed5eb17a0426516170aabfd993b93ab1614cd). Define its finite signed boundary charge

    sigma = nu - 1_[0,infty) lambda
          = (1/2)delta_0 + g(t)1_(t>0)dt,
    g(t) = U'(t)/2 - 1,   |g(t)| <= 2^(-t).

The mass m=sigma(R)=1/3 follows by taking U(t)/2-t ->1/3. Its density is continuous away from t=1 on the positive half-line, with a jump -1/2 at 1. Define the reference mark measure

    rho_L = 1_[0,L] lambda + sigma + (reflection at L)_* sigma.

This is allowed to be signed; it is a reference distribution, not a Sidon construction. It is equivalently nu + reflected nu - lambda. The reflected charge sits at the right boundary. Define the universal even pair-charge measure K by

    K = (1/2)delta_0 + F(|t|)dt,
    F(t) = -t + 2/3 + 2 int_t^infty g(s)ds
                      + g(t) + 2 int_0^infty g(s)g(s+t)ds  (t>0).

## 2. All-scale bridge theorem (conditional, written)

If the saturation sequence exists, then locally vaguely on the entire real line,

    D_N -> D_* := (1/2)delta_0 - K = -F(|t|)dt.

In particular F<=0 almost everywhere is a necessary condition, and the missing-distance distribution is fixed beyond the support [0,1] of the original kernel. No positive F region is established. Unlike an energy inequality, this is a reconstruction theorem for the limiting defect distribution.

### Proof

(a) The pinned bounds and exact overlap give Q <= N-1+(2/3)M+o(M), and Q >= k²M²/[M²+(4/3)(k-1)M+1/3]. Expanding at saturation gives the matching Q=N+(2/3)M+o(M). Hence

    p² ~ 2sqrt(N),
    k/p = Q/M = L+2/3+o(1),
    M/p² = Q²/(k² M) = L+o(1).

The final equality uses the exact saturation coefficient: the two constant-order corrections 4/3 and 2(2sqrt(2)/3)/sqrt(2) cancel. Do not replace p by its leading equivalent when subtracting a diverging baseline.

(b) For centered boxcar b_r=1_[-r/2,r/2], the exact renewal reference in the earlier inverse is rho_L*b_r (after the fixed half-cell shift). The projection residual gives

    int_0^1 4r ||(mu_N-rho_L)*b_r||_2² dr ->0.

Here L² may be taken on the real line: outside the original shifted smoothing domain [-1/2,L+1/2] the empirical convolution vanishes and the reference is exponentially small in L, by |g(t)|<=2^(-t). For any subsequence select a further one on which the integrals are summable; for almost every fixed r in (0,1) the error e=(mu_N-rho_L)*b_r has L² norm tending to zero. Fix such r. Its total integral is r(k/p-L-2/3)=o(1).

(c) Put f=rho_L*b_r. It is r 1_[0,L] plus a correction with uniformly bounded L² norm, by the finite total variation of sigma and the bounded boxcar boundary strips. For any bounded shift t, the scalar product of e with a translate of f tends to zero: the correction uses Cauchy-Schwarz, while the indicator contribution is the integral of e over a translate of [0,L], equal to its full integral o(1) minus an O(1)-width boundary contribution o(1) and exponentially small tails. The bounds are uniform on compact t-sets. Also the autocorrelation of e is bounded by ||e||². Consequently

    (mu_N*tilde(mu_N))*tri_r
      - (rho_L*tilde(rho_L))*tri_r ->0

locally uniformly, where tri_r=b_r*tilde(b_r)=(r-|t|)_+.

(d) Expand the reference autocorrelation. Lebesgue on [0,L] contributes (L-|t|)_+ dt. The two self-correlations of the charges contribute 2 sigma*tilde(sigma), with atom 1/2 at zero and density g(t)+2 int g(s)g(s+t)ds for positive t. Cross terms between the left and right charges vanish locally as L->infty: their supports separate except exponentially decaying tails. Cross terms of the uniform interval and the charges contribute density 2m+2 sigma((t,infty)) for t>0, i.e. 2/3+2 int_t^infty g. This gives

    rho_L*tilde(rho_L) - L lambda -> K

locally vaguely, and after convolution with tri_r locally uniformly (directly by the same expansion and the exponential bound). This also verifies the stated formula rather than postulating it.

(e) Exact Sidon uniqueness gives

    mu_N*tilde(mu_N)
      = p^(-2) sum_(|d|<N) delta_(d/M)
        + (k-1)/p² delta_0 - D_N.

After convolution with tri_r the full lattice term differs from L r² by o(1), uniformly on bounded t: the Riemann sum for a fixed Lipschitz compact triangle has O(1/M) error before multiplication by M/p², hence O(1/p²) error after multiplication; use M/p²=L+o(1). Also (k-1)/p² ->1/2. Thus

    D_N*tri_r -> ((1/2)delta_0-K)*tri_r.

To remove the smoothing, first obtain local mass bounds for D_N from its nonnegativity and the locally uniform bound on D_N*tri_r: integrate over a fixed enlargement of any compact interval so every atom in the interval contributes the full r². Extract a vague subsequence with limit D. For each good r, tri_r is compact and continuous, so D*tri_r=D_* *tri_r. Choose good r decreasing to zero; tri_r/r² is an approximate identity, hence D=D_* distributionally and vaguely. Every original subsequence has a further subsequence with this same limit. This proves the claim. The argument uses positivity of the missing-distance measure to justify deconvolution, rather than dividing by the Fourier transform of a boxcar with zeros.

## 3. A new boundary prediction, not a contradiction

The earlier short-band ledger proves D_*=0 on (-1,1). F is continuous on (0,1) and (1,infty): the tail integral and the correlation integral are continuous (the latter by L² translation), and g has only the indicated jump. Hence F(t)=0 on 0<t<1, and

    F(1+)=-1/2.

The limiting missing positive distance measure normalized by sqrt(N) instead of p² is 2 D_* on t>0. Its density thus has right limit 1 at t=1, while it is zero below 1. More precisely,

    lim_(epsilon down to 0) (1/epsilon) lim_(N->infty)
       #{M<d<=(1+epsilon)M : d not in Delta(A_N)} / sqrt(N) = 1.

The N-limit is conditional on saturation; the boundaries of the interval carry no atoms of D_*. This predicts compulsory holes just past the kernel width, not a gap in the mark set. It is a new place to test cross-cut constraints. A preliminary floating-point numerical check of F at several t>1 values was negative; this is not an exact sign proof or evidence of realizable Sidon sets.

## 4. Bridge to cyclic defects without a matched modulus

Use physical circumference N, r_A(d)=1_(d in Delta(A))+1_(N-d in Delta(A)), for positive d below any fixed multiple of M (eventually less than N/2). Define the signed seam charge

    J_N = (1/sqrt(N)) sum_(1<=d<N/2) (r_A(d)-1) delta_(d/M).

At any fixed bounded t>=0, the positive long-distance occurrence at N-d is exactly an end-to-end pair with sum of scaled endpoint distances (d-1)/M. Sidon uniqueness makes this a count of distances, not a multiplicity. Vague convergence of the endpoint mark measures to nu implies local convergence of the convolution: compact t support bounds both endpoint coordinates, and the vanishing 1/M offset is harmless. Normalization p²/sqrt(N)->2. The short missing-distance term converges by section 2. Hence on [0,infty),

    J_N -> J_* := 2 nu*nu - 2 D_* restricted to [0,infty).

In particular on [0,1),

    J_* = (1/2)delta_0 + (1+t/2)e^t dt,

since nu=(1/2)delta_0+(1/2)e^t dt on that interval. This subsumes the microscopic half-unit doubled-class count and specifies the continuum cyclic signed defect at transition scale. It does not separately identify long-range missing and duplicated classes beyond the first band, nor assume matched modulus/cardinality.

## 5. Exact finite bridge and next gate

The discrete analogue of (e) and its convolution identity is replayed by `node research/sidon-three-defect/renormalized-defect-replay.cjs`. On all 905 Sidon subsets of [0,N-1] for N=1..11: 263,033 autocorrelation convolution checks, 263,033 full-lattice-minus-holes checks, and 7,538 physical seam balance checks. Exact arithmetic, no analytic or Lean verification claimed.

New attack target: the joint realizability of (mu_N,D_N,J_N), including the owner position of each present difference. Pair marginals alone do not force a bad window. Need an independent constraint involving three or four marks that excludes the universal charge K/J_*; test the discontinuity at t=1 against four-mark pairing and cross-cut conservation. A positive F region would itself contradict saturation, but none is proved. This is a bridge of necessary conditions, not a new coefficient.
