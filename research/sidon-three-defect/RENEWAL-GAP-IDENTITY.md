# Renewal gap identity and escape of missing cyclic classes

2026-12-10. Independent follow-up to PR #38 at 03967b09dcc816b8e03090ccf42f137b465a980c. Complements the parallel HZ first-cell and exact-vector audits rather than duplicating them. Written analytic proof, exact finite trim replay, and floating-point renewal quadrature; no Lean certification, novelty claim, improved universal #30 bound, or submission. The inverse theorem in BOUNDARY-RENEWAL-INVERSE.md is a research input, not a kernel-certified premise. Current benchmark: Umaru's 2 sqrt(2)/3 (Tao catalog https://teorth.github.io/optimizationproblems/constants/5a.html).

## 1. Scope and exact HZ transfer

Assume a sequence A of ordinary Sidon subsets of [0,N-1] with k=sqrt(N)+(gamma0+o(1))N^(1/4), gamma0=2 sqrt(2)/3. Use the previously written boundary-renewal inverse theorem, which gives the endpoint measure (1/2)dU on the scale M~sqrt(2)N^(3/4), with U the renewal function for the uniform probability density on [0,1]. Its two endpoint concentrations are (1/sqrt(2)+o(1))N^(1/4) each at widths o(N^(3/4)).

For a fixed feasible symmetric HZ histogram certificate (see the exact definitions in https://github.com/Svyable/erdos-30/blob/7a6e76d582aa4eb12bc9265c8654b1faea418239/research/hou-zhao-optimize/README.md), use scale H~sigma N^(3/4), sigma=sqrt(a/b), and put rho=sqrt(2)/sigma. The following calculation requires rho>=1, satisfied by the optimized certificate.

Let K_r be the probability density on [0,1] with height m_grid*p_(r,i) on mesh cell i. Let w_r(x) be the associated left boundary step weight, equal to 1 for x>=L. Denote mixing weights by lambda_r. Then

    a=sum lambda_r ||K_r||_2^2,
    b=1+2 sum lambda_r integral_0^infty(w_r^2-1).

The normalized empirical measure (N/(kH)) sum delta_(point/H) converges vaguely at the left endpoint to nu_rho, whose cumulative function on x>=0 is

    nu_rho([0,x])=(rho/2) U(x/rho).

The right endpoint is its reflection. For every fixed finite x-range the normalized smoothed occupancy tends in L^2 to g_r=K_r*nu_rho. To justify this for step kernels, each convolution is a finite linear combination of interval masses. Vague convergence gives pointwise convergence except when an interval endpoint is a limit-measure atom; these x form a finite exceptional set on any compact interval. Local mass is uniformly bounded by vague convergence and compact cutoff functions, so dominated convergence gives L^2. The block-dilated discrete grid differs from the step convolution only by endpoint shifts of O(1/H) in these intervals; for continuity points the same convergence follows by squeezing. Multiplication by sqrt(N) instead of N/k is immaterial because k~sqrt(N). The projection coefficient sqrt(N)*P/||Q||^2 tends to 1 by the three-defect identity and k~sqrt(N). Thus this is the actual Umaru profile transferred to HZ at the actual benchmark, NOT a claim that HZ saturation at its larger coefficient would satisfy the Umaru inverse theorem.

Define per-end penalties

    E = sum lambda_r integral_0^infty (g_r-w_r)^2,
    C = sum lambda_r integral_0^infty g_r(w_r-1).

The asymptotic variance penalty N^(1/4)V/2 has liminf at least sigma E, by restricting the norm to disjoint finite scaled strips at both ends and then letting strip width tend to infinity. Covering slack B/N^(1/4) tends to 2 sigma C: covering at offset y in the scaled strip is integral K_r(t) w_r(y+t)dt, a continuous piecewise-linear function minus 1 with compact support; it is nonnegative in the weighted sum by feasibility and converges under vague convergence. Fubini gives exactly C as its integral against nu_rho. Reflection gives the factor 2. These statements presume the pinned HZ block-dilation and reflected boundary convention; no claim about arbitrary alternative Q shapes is made.

## 2. An exact renewal correlation identity

We prove the identity responsible for the numerical gap cancellation. Use the unscaled renewal measure nu=(1/2)dU=c delta_0+u(t)dt, c=1/2, with u zero on t<0. For clarity, U(t)=0 for t<0, and for t>=0

    U(t)=sum_(n>=0) Prob(X_1+...+X_n<=t)
        =sum_(j=0..floor(t)) (-1)^j exp(t-j)(t-j)^j/j!,

where X_i are independent uniforms on [0,1], with the n=0 atom included. The last formula follows by inclusion-exclusion on the n-dimensional simplex and summing the exponential series. The standard uniform-renewal exponential convergence used in the prior inverse theorem gives U(t)=2t+O(1) with exponentially decaying residual about its affine limit; the renewal equation gives u(t)=(U(t)-U(t-1))/2, hence u(t)-1 decays exponentially. Alternatively use the uniform-renewal estimates in https://github.com/hhmm-umr/finite-sidon-upper-bound/tree/d0fed5e. The renewal measure Laplace transform is

    hat nu(z)=(1/2)/(1-(1-exp(-z))/z)
             =1/z+1/3+O(z)  as z->0+.

Consequently integral_0^infty(u-1)=-1/6 (subtract the atom c and the transform of Lebesgue measure; use integrable convergence). In particular nu([0,T])=T+1/3+o(1).

For d>0 put

    R(d)=c u(d)+integral_0^infty [u(x)u(x+d)-1] dx.

We claim R(d)=d/2 for 0<d<1. The renewal equation u=c*1_[0,1]+u*1_[0,1] implies u(t)=c exp(t) on 0<t<1. In distributional derivatives on the whole line,

    u'(t)=u(t)-u(t-1)+c delta_0-c delta_1.

For 0<d<1, differentiating R (split at x=1-d to account for the jump -c) gives

    R'(d)=R(d)-R(1-d)+1-d.

Indeed the integral of u(x)u(x+d-1) has lower support x>=1-d; after shifting this term by 1-d its finite renormalized difference from the first correlation term is 1-d. The jump term -c u(1-d) and derivative c u(d) combine with those correlation terms to form the two R terms. This differentiation is justified by boundedness of u and exponential decay of its derivative off the indicated jump; all renormalized integrals converge absolutely. Differentiating once more in (0,1) and substituting the same equation at 1-d gives R''(d)=0. Substituting a general affine function yields slope 1/2, so R(d)=r0+d/2 there.

For d>1 the same derivative calculation, now without a boundary shift or a jump in the integrand, gives R'(d)=R(d)-R(d-1). Also

    R(infinity)=c+integral(u-1)=1/3.

Thus R(d)-integral_(d-1)^d R(t)dt is constant on (1,infinity) and its limit is zero. Define I(d)=integral_0^1 (1-s)R(d-s)ds. Its derivative for d>1 is R(d)-integral_(d-1)^d R=0 (integration by parts in the convolution, valid also across the integrable jump). As d->1+ this gives I(1+)=r0/2+1/6, while as d->infinity I(d)->1/6. Therefore r0=0, proving the claim. The value at d=1 itself is immaterial to density-kernel integration.

On scaling to nu_rho, the atom is c_rho=rho/2 and the continuous density is u_rho(x)=u(x/rho). The same correlation expression R_rho(d)=rho R(d/rho) is d/2 for 0<d<rho. The renormalized first mass is nu_rho([0,T])=T+rho/3+o(1).

## 3. Kernel energy and exact cancellation

For any bounded probability density K supported on [0,1], rho>=1, let g=K*nu_rho and mu_K=integral t K(t)dt. By Fubini and the preceding first mass,

    integral_0^infty(g-1)=rho/3-mu_K.

To evaluate the renormalized square, expand g=c_rho K+K*u_rho and integrate on [0,T]. For distinct shifts s,t in [0,1], with d=|s-t|, the continuous-continuous term minus T tends to

    -max(s,t)+integral_0^infty[u_rho(x)u_rho(x+d)-1]dx.

The two atom-continuous cross terms add c_rho u_rho(d), and the atom-atom term adds c_rho^2||K||_2^2 after integration. All shift-dependent remainders converge uniformly in s,t by exponential decay, so Fubini and passage to the limit are justified. The diagonal s=t is negligible in the two-shift Lebesgue integral; the atom-atom term has already been counted separately. Because 0<d<rho a.e., R_rho(d)=d/2. Since -max(s,t)+|s-t|/2=-(s+t)/2, we obtain

    integral_0^infty(g^2-1)=c_rho^2||K||_2^2-mu_K.

Subtract twice the first mass residual:

    integral_0^infty(g-1)^2
       = mu_K-2rho/3+(rho^2/4)||K||_2^2.                  (1)

For symmetric K, mu_K=1/2. This proves the asserted exact kernel identity; no numerical integration is needed for it.

For the HZ certificate, algebra cancels the mixed term:

    E+2C = sum lambda_r integral[(g_r-1)^2+w_r^2-1]
         = 1/2-2rho/3+rho^2 a/4+(b-1)/2
         = b-2rho/3,

where rho^2=2b/a. Hence

    sigma(E+2C)=sqrt(ab)-2sqrt(2)/3.                       (2)

The full gap above the current registered coefficient is accounted for by the limiting endpoint variance and covering penalties alone. In the three-defect identity, all other terms are nonnegative. Conditional on existence of the benchmark-saturating sequence and the written inverse theorem, the endpoint contributions therefore exhaust the available slack, and the HZ difference defect and any variance beyond these limiting contributions must have vanishing scaled remainder. This does not establish existence of a saturating Sidon set. It rules out obtaining a strict improvement simply by reevaluating this prescribed profile with these fixed HZ certificates (symmetric, sigma<=sqrt(2)). It does not rule out an additional independent obstruction to realizing the profile.

## 4. Numerical replay and actual parameters

Pinned source: cert_m128_L6_R8.json at erdos-30 commit 7a6e76d582aa4eb12bc9265c8654b1faea418239 (linked above; replace README path by certs/cert_m128_L6_R8.json). Independently computed BigInt fractions:

    a = 132254557469390834319930999218688 / 100000000000000000000000000000000
    b = 8603455307081380931149379697264388 / 12800000000000000000000000000000000

Double-precision values: a=1.3225455746939083, b=0.6721449458657326, sigma=1.4027292551219064, rho=1.0081871160876235, gamma=0.9428373792481931. The actual endpoint atom is rho/2=0.5040935580438117 in HZ measure units, not 1+b or sqrt(1+b); those scalars do not determine Q.

Quadrature used 4-point Gauss-Legendre on all cells split also at x=j*rho+i/m_grid (the renewal expression changes at such points). At cutoff 12:

    J=sum lambda integral(g_r-1)^2 = 0.16394772887444745
    E=0.000015476517909629217
    sigma*E=0.000021709364439255034
    2*sigma*C approximately 0.0000066283016860653
    sigma*(J+(b-1)/2)=0.00002833766612532034
    gamma-gamma0=0.000028337666129640837

The J target from (1) is 0.1639477288744507. Cutoffs 4,6,8,10,12 gave penalties 0.0000283275176921243, 0.00002833766365377915, 0.00002833766612532034, 0.00002833766612532034, 0.00002833766612532034. These are floating-point diagnostics only, not interval-enclosed error bounds. Equation (2) is the written exact result.

## 5. Matched-cardinality trimming forces missing classes to escape

Now assume N=v=m(m-1)+1 along a hypothetical benchmark-saturating sequence A, so k=|A|=m+(gamma0+o(1))sqrt(m). Let L,R be the endpoint clusters, each of size (1/sqrt(2)+o(1))sqrt(m), in strips of width s=o(m^(3/2)). Set M=A minus (L union R). The finite short-distance budget from BULK-CLUSTER-BUDGET.md (linear windows) implies, uniformly for any sequence h=o(m^(3/2)):

(i) holes_A(h)=o(m);
(ii) the number of pairs between L union R and M of distance <=h is o(m);
(iii) every interval of width O(h) contains o(sqrt(m)) points of M.

For (i)-(ii), take H with max(m,s,h)=o(H), H=o(m^(3/2)). All endpoint-internal distances, all missing distances of A <=h, and all endpoint-middle distances <=h are distinct, disjoint, and absent from Delta(M). The endpoint-internal distances alone number (1/2+o(1))m. The weighted linear deletion inequality from the cluster budget bounds the total triangular weight sum of those forbidden distances by m/2+o(m), and every distance under consideration has weight 1-o(1). This proves the two estimates. For (iii), a third disjoint cluster of epsilon sqrt(m) points along a subsequence violates the quadratic cluster budget already saturated by L,R. These facts are conditional on the actual profile and size, not numerical assertions.

Delete ANY k-m points from M to obtain B with |B|=m, keeping L,R intact. This is possible for all large m and costs O(sqrt(m)) marks. A lost short difference either comes from a pair of middle points with a deleted endpoint or from a pair between a middle and endpoint-cluster point. The former is bounded by (k-m) times the maximum number of middle neighbors within h, which is o(m) by (iii); the latter is o(m) by (ii). Thus

    holes_B(h)=o(m) for EVERY h=o(m^(3/2)).                (3)

This handles the cardinality mismatch explicitly; the original A is not itself of matched cardinality.

For s=o(h), h=o(m^(3/2)), put C_B(h)=#{d<=h:v-d in Delta(B)}. Every pair L x R has ordinary difference >=v-h for all sufficiently large m. Conversely every pair of such long difference has both points within h of the corresponding ends. By (iii) those strips contain at most |L|+o(sqrt(m)) and |R|+o(sqrt(m)) marks, respectively. Consequently C_B(h)=(1/2+o(1))m. The finite identities

    Z_B(h)<=holes_B(h),
    C_B(h)-holes_B(h)<=P_B(h)<=C_B(h)

follow immediately from the positive-integer-difference definitions in CYCLIC-DEFECTS.md; Z_B(h),P_B(h) count missing and duplicated cyclic classes only for d<=h. Combining yields

    P_B(h)=(1/2+o(1))m,    Z_B(h)=o(m).                    (4)

At matched modulus Z_B=P_B globally. In particular Z_B>= (1/2-o(1))m, and for every h=o(m^(3/2)) at least (1/2-o(1))m missing cyclic classes must occur at d>h. Even if h is smaller than s, the escape conclusion follows from (3) and the global lower bound obtained at any admissible larger scale.

This is a stronger pin of the localization problem: the short-scale cyclic excess is the seam duplication, not a short-scale missing-class deficit. If a benchmark-saturating sequence exists, matched-cardinality trimming produces replacements with this exact opposite localization. This is NOT an unconditional construction of such replacements, and does NOT refute a universal localization theorem with endpoint hypotheses; proving such a theorem would rule out saturation. Counting, cardinality balance, and the HZ profile transfer alone do not prove it.

## 6. Replay and next target

The attached renewal-gap-replay.cjs uses the pinned certificate; it computes a,b exactly with BigInt and performs the stated quadrature. The finite trim inequalities were separately replayed on every ordinary Sidon subset of [0,6] and [0,12], every strip-width pair 1<=s<=h<=(v-1)/2, and every deletion subset of its middle. Output of trim-replay.py:

    {'trim': 68265, 'seam': 51379}

These are finite combinatorial checks, not certification of asymptotic estimates or the renewal theorem. Lean/lake were absent in the local runtime; no build or axiom audit performed. PR #38's finite kernel audit remains a separate workstream.

Next highest-value task is an intrinsic realization obstruction for the boundary-renewal profile and its saturated linear short-difference packing. A universal bound requiring missing cyclic classes at microscopic scales under the exact endpoint hypotheses would suffice, but its proof must use structural constraints beyond the balance/variance identities. The full-range Frobenius gap remains open; its current scale squeeze cannot be repaired by changing HZ weights. No improved #30 bound is claimed.
