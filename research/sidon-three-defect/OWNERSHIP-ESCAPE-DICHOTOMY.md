# Ownership escape, and exact closure of the pair-defect sign route

2026-12-10. Definition-first extension of RENORMALIZED-DIFFERENCE-DEFECT.md, SHORT-BAND-OWNERSHIP-LEDGER.md and the four-mark involution in PR #44. Written analytic proofs and exact finite arithmetic replay; not Lean-certified, no improved bound or novelty claim. The two conclusions are independent: section 1 is a renewal identity, section 2 is an exact finite ownership inequality, and section 3 is conditional on Sidon saturation.

## 1. Solve the pair-charge formula exactly

Let U be the pinned uniform renewal function, zero on negative inputs, with U(0)=1. Put, for t>=0,

    h(t)=U(t)/2-t-1/3,
    g(t)=U'(t)/2-1 (a.e. on t>0),
    R(t)=2 int_0^infty g(s)g(s+t) ds.

Both h and g decay exponentially by the pinned renewal estimates; R is continuous and decays exponentially. Then

    R(t)=h(t)  (t>=0).

Proof: for 0<t<1, g(t)=e^t/2-1; g has a jump -1/2 at t=1 and no other positive jump. Away from the piecewise breakpoints, g'=g+1 on (0,1), and g'(u)=g(u)-g(u-1) for u>1. On compact ranges away from 1 the derivatives are bounded, and the exponential bound gives integrable domination in the tail. Split the integral for R at s=1-t and differentiate, retaining the jump contribution -g(1-t). For 0<t<1,

    R'(t)=R(t)-R(1-t)+2 int_0^(1-t) g(s)ds-g(1-t)
         =R(t)-R(1-t)+e^(1-t)/2-2(1-t).

The same inhomogeneous equation holds for h by substitution of h(t)=e^t/2-t-1/3. Therefore q=R-h satisfies q'(t)=q(t)-q(1-t). In particular q is C^2 there and q''(t)=q'(t)+q'(1-t)=0. A linear q satisfies the reflected equation only if its slope is zero. Thus q is constant on [0,1] by continuity. For t>1 there is no jump in the translated g(s+t); the delay equation gives R'=R(t)-R(t-1) (a.e.), as well as h'=h(t)-h(t-1). By the method of steps, q is constant on every subsequent unit interval: on [n,n+1], its difference from the known constant solves z'=z, z(n)=0. Exponential decay forces this constant to vanish.

The earlier pair-charge density is

    F(t)=-t+2/3+2 int_t^infty g(s)ds+g(t)+R(t).

Since int_t^infty g=-h(t) and U'=U(t)-U(t-1), direct substitution yields

    F(t)=R(t)-h(t)-U(t-1)/2 = -U(t-1)/2   (a.e. t>0).

This sign identity holds independently of the existence of Sidon saturators. In particular the prior all-scale reconstruction, conditional on saturation, gives the missing-positive-distance measure (normalized by sqrt(N), with coordinate d/M)

    U(t-1) dt   on [0,infty).

It vanishes below 1 and jumps to 1 just above 1. For t>1 the density is positive. Thus the hoped-for positive region of F is not available: the pair-marginal sign test is genuinely exhausted, not just numerically inconclusive. No claim of realizability follows.

## 2. Define the microscopic seam ownership escape

For a finite Sidon set A subset [0,N-1], let E_L and E_R be disjoint endpoint strips contained in [0,w] and [N-1-w,N-1] with 2w<N-1. Define offset sets L=E_L and R=(N-1)-E_R. Write l=|L|, r=|R|.

Let

    I = Delta(L) union Delta(R)       (internal positive distances)
    C = {1+x+y : x in L, y in R}     (complements of end-to-end distances)
    Esc = C minus I                  (seam distances not owned internally)

The two sets of internal differences are disjoint by Sidon uniqueness; the cross-sum map is injective because each cross pair has a distinct physical positive difference N-(1+x+y). Hence

    |I|=choose(l,2)+choose(r,2),   |C|=lr,
    2(|Esc|-|I minus C|)=l+r-(l-r)^2.

For any real h>=0 define

    l0=|L intersect [0,h]|, r0=|R intersect [0,h]|,
    l1=|L intersect (h,2h]|, r1=|R intersect (h,2h]|.

The following is an exact finite inequality:

    2|Esc| >= (l0-r0)^2+l1^2+r1^2-(l-r)^2
                +l+r-l0-r0-l1-r1.

Proof: every element of C at most h uses two offsets at most h, so |C intersect [1,h]|<=l0*r0. Every internal pair in either prefix [0,h] or shell (h,2h] has difference at most h. All four sets of such differences are disjoint. Hence |I intersect [1,h]| is at least choose(l0,2)+choose(r0,2)+choose(l1,2)+choose(r1,2). Subtract, lower bound |I minus C| by this difference, and use the exact cardinality identity above.

The shell remainder l+r-l0-r0-l1-r1 is nonnegative. This inequality tests ownership rather than occupation, and uses no matched cyclic modulus. It is valid even if Esc contains distances entirely missing from A.

## 3. Bridge from escape to deep-bulk ownership

Assume the Umaru saturation sequence and the earlier written inverse and short-band results. Choose shrinking endpoint strips with w_N=o(M), l,r=(1/sqrt(2)+o(1))N^(1/4). The complement distances in C lie at most 2w_N+1=o(M). By the all-short-distance occupation law, only o(sqrt(N)) of these can be absent from Delta(A). Each remaining escaped distance has a unique realizing short pair not entirely within either microscopic cluster.

For any fixed R0>0, the number of these pairs having an owner mark within R0*M of either physical endpoint is o(sqrt(N)). Indeed after deletion of the two strips the normalized boundary mark measures converge to the atom-free measure (dU-delta_0)/2. A cluster-retained pair at distance o(M) uses a retained point in a shrinking neighborhood of zero, which has o(N^(1/4)) retained marks by vague convergence to the atom-free limit. A retained-retained pair within distance o(M) in a bounded endpoint coordinate region has o(N^(1/2)) possibilities: take the product of the two bounded restricted measures, then squeeze the diagonal neighborhoods using atom-freeness. A cross-end pair cannot realize a distance o(M). These arguments are uniform for the finite number of ends.

Thus, apart from o(sqrt(N)) exceptions for each fixed R0, every escaped seam distance is owned by a pair in the deep bulk. Diagonal choice permits R0=R_N->infinity slowly. The endpoints of the long complementary pair lie in E_L,E_R, so the short owner (x,y) is nested between those endpoints (a,b). The alternate cyclic pairing gives the distinct doubled class

    e=min(y-a,b-x),  (y-a)+(b-x)=N.

It has e/M->infinity uniformly for those retained owners. The four-mark involution (PR #44) gives injectivity: the unique realizing pairs of e recover the same four marks, the original inner/outer pairing, and d=y-x. An even N causes no exception at e=N/2, since that would give two distinct equal positive differences, forbidden by Sidon uniqueness. Consequently at least |Esc|-o(sqrt(N)) distinct doubled cyclic classes escape every fixed transition-scale band (not necessarily every fixed macroscopic fraction of N).

Let alpha_N=max over h>=0 of the largest of |l0-r0|, l1, r1, divided by N^(1/4). The finite inequality implies

    |Esc|/sqrt(N) >= alpha_N^2/2 - o(1),

uniformly in h, since l-r=o(N^(1/4)). Therefore either:

* along a subsequence a positive fraction of microscopic seam differences has deep-bulk owners and injective doubled-class partners beyond the transition scale; or
* if |Esc|=o(sqrt(N)), the two endpoint cumulative counts balance uniformly to o(N^(1/4)), and every multiplicative shell (h,2h] on each end has o(N^(1/4)) marks, uniformly in h.

The latter is a multiscale diffusion requirement on the microscopic endpoint atoms. It is NOT a contradiction: concentration in o(M) is consistent with distributing mass across an increasing number of dyadic scales, and no uniform rate from the inverse theorem is known. The former is likewise not a contradiction: moving-window uniformity does not bound the total number of dispersed short owners below sqrt(N).

## 4. Next exact target

Introduce the owner map o_A(d)=(x,x+d) for d in Delta(A), and the seam-to-owner transport graph on C, using o_A(d) and the complementary long pair. Seek a bound on the total mass of Esc using the prescribed short-band deficit and the four-mark incidence relations, or show that the multiscale diffusion alternative violates near-complete short-distance occupation. The new dichotomy is quantitative at every shell; neither horn has been excluded. It would be invalid to replace a dyadic shell lower bound of order 1/log^2(N) by a positive constant.

The pair-charge sign route is closed; the new information is the joint ownership, not another scalar kernel optimization.

## 5. Exact finite replay

Run node research/sidon-three-defect/ownership-escape-replay.cjs. Independently executed exhaustive integer checks: 1,368 Sidon subsets of [0,N-1] for N=1..12; 6,727 endpoint-strip cases; 71,721 threshold inequalities; 236 nested alternate-pair identities; 2,958 instances with strictly positive right-hand side. The replay checks finite identities, not the analytic limit or a new bound. No Lean build run for these new statements.
