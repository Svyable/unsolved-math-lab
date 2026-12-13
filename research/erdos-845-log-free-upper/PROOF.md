# Log-free critical smooth-sum upper bound by amortized grid energy

Status: WRITTEN complete argument, independent review pending; the Lean arithmetic core is a candidate until CI returns exit 0. This is not a resolution of the already-disproved original Erdős 845 question. It proves a sharp quantitative variant, subject to review. The binary lower side is certified at PR #119 and the all-cutoffs extension PR #178. The main new step removes the logarithmic delay loss in Wang's critical carry method. No external source code copied. Priority not established.

## 1. Abstract averaging theorem (the new flip)

Let w_0,...,w_L >= 1 be real grid spacings with w_(t+1)=m_t w_t/2, where each m_t is a positive odd integer. Start with f_0 uniform on [0,w_0). At step t replace f_t by its average on each consecutive interval [j m_t w_t,(j+1)m_t w_t), j>=0. This is constant on the fine grid of spacing w_(t+1). All f_t are nonnegative, nonincreasing, compactly supported, probability densities; M_t=f_t(0+) is positive and nonincreasing, M_0<=1. Write E_t=integral f_t^2 <= M_t.

Theorem: M_L <= 48/sqrt(L+1), uniformly in the sequence.

### Energy and persistence

At a positive fine boundary x=n w_t, let a_t(x)=f_t(x-)-f_t(x+)>=0 (zero if no jump). Call it active if m_t does not divide n. At an inactive boundary x, the averaging blocks immediately to the left and right have averages respectively >=f_t(x-) and <=f_t(x+), so a_(t+1)(x)>=a_t(x); x is also on the new fine grid.

In a block I of length g=m_t w_t, the energy loss is

  integral_I f_t^2 - (integral_I f_t)^2/g
    = (1/g) integral_{u<v in I} (f_t(u)-f_t(v))^2 du dv.

Because f_t is decreasing, the squared difference is at least the sum of squared jumps between u and v. An active boundary x has distances l,r>=w_t to the ends of I. Its contribution is at least l*r/(l+r) * a_t(x)^2 >= w_t*a_t(x)^2/2. Hence

  E_t-E_(t+1) >= (1/2) sum_{active x} a_t(x)^2.    (1)

No cross term is subtracted; every jump is charged simultaneously using nonnegativity.

### Arithmetic delay budget

If x=n w_u is on the fine grid at an earlier time t<=u, then x/w_t=n*(m_t...m_(u-1))/2^(u-t) is integral. Oddness gives 2^(u-t)|n. Thus an active event (u,x) can receive at most 1+v2(n) charges from earlier times at that same physical point, before its first active event.

For any integer N>=1,

  sum_{n=1}^N (1+v2(n))^2
    = sum_{j>=0} (2j+1) floor(N/2^j)
    <= N sum_{j>=0} (2j+1)/2^j = 6N.             (2)

This is a spatial second-moment bound, not a uniform pointwise delay bound.

### Block estimate

Fix times s<e, l=e-s, M=M_e, R=2/M, d=floor(log2 R)+1. Since M<=1, R>=2 and d<=R. At any t in [s,e), the total jump mass at 0<x<=R is M_t-f_t(R+)>=M-1/R=M/2, by monotonicity and integral one.

For each t=s,...,e-d-1, charge each jump at x<=R to its first active event u in [t,e-1]. This event exists: if all intervening steps were inactive, x would be on the fine grid at e, with index n_e=x/w_e<=R divisible by 2^(e-t)>R, impossible. Before the charge event the jump never decreases. At (u,x=n w_u), the total charged mass is <=(1+v2(n))*a_u(x).

If l>=2d, the charged mass is at least (l-d)M/2>=lM/4. Apply finite Cauchy-Schwarz to active events at x<=R. Equations (1) and (2), with n<=R, give

  (lM/4)^2 <= (6lR) * (2(E_s-E_e)) <=12lR E_s.

Therefore l M^2 <=192 R E_s =384 E_s/M. In particular if M_s<=2M, then l M^2<=768. If instead l<2d, l M^2<2R M^2=4M<=4, the same bound. We have proved

  M_s<=2M_e  implies  (e-s)M_e^2<=768.           (3)

### Time-halving induction

Induct on L to prove (L+1) M_L^2<=2304. At L=0 it is <=1. For L>=1 put s=floor(L/2). If M_s>2M_L, then M_L^2<M_s^2/4<=2304/(4(s+1))<=2304/(L+1). Otherwise apply (3) and L-s>=(L+1)/3 to obtain the same estimate. This proves the theorem.

## 2. Exact transfer to carry survival

Let p>=3 be odd. On a critical strict window [a,pa), let w_i be the least number of form 2^i p^j >=a. For active columns w_i belongs to [a,pa); the p-exponents are nonincreasing with i. Consecutive weights satisfy w_(i+1)=2 w_i/m_i with m_i an odd positive power of p.

In a comparison of two canonical low-column encodings of the same residue, let D be their nonnegative prefix difference before column i. It is divisible by 2^i by residue equality and by the p-power of w_i because all earlier terms have at least its p-exponent. Hence n=D/w_i is integral. If n is even the digits agree, and if odd they are opposite. The old digit is independent uniform after conditioning on earlier old digits. Thus with independent fair bit B, the next normalized difference is

  F_(m,B)(n)=m floor((n+B)/2).

The pathwise inverse threshold is G_(m,B)(h)=2 ceil(h/m)-B for h>=1; h<=F(n) iff G(h)<=n. Consequently survival after L higher columns from n0 is exactly P(H_L<=n0), with H_0=1 and reversed multipliers/bits.

Represent each reverse threshold probability mass at h by constant density on [(h-1)w,h w), where w is the corresponding physical mesh divided by a. Grouping m consecutive old cells and splitting into two equal masses is exactly the averaging operation in Section 1, since the new mesh is m w/2. The starting density is uniform on its first cell. All these normalized meshes are in [1,p], and the final mesh is <=p. Thus

  P(H_L<=n0) = integral_0^(n0 w_final) f_L
      <= 48 p n0/sqrt(L+1).                     (4)

For a positive endpoint increase from replacing a by pa, n0<=(p-1); for using both closed endpoints, n0<=(p+1). The bound is uniform in a and in the phase of the actual coefficient sequence.

## 3. Octave count, strict and closed

Fix K>=1 and T=2^(K-1). Use cutoffs T<t<=2T (integer least terms suffice), and low valuations i<K. Every such low valuation has exactly one strict-window weight w_i(t) in [t,pt). The 2^K choices give a complete set of residues modulo 2^K, by first differing valuation. For each residue r denote its unique low sum by L_t(r). Higher terms are pure powers of 2, except possibly an extra p*2^K at the closed endpoint t=2^K, so all possible higher contributions across the octave are bounded in number by a constant depending only on p.

As t increases by one, at most one low column changes: at a=2^i p^j it replaces a by pa. For fixed r the low digits below i agree; at i the old and new digit agree (p odd), and the difference increases by 0 or (p-1)a. Higher differences stay nonnegative by the recurrence above. Hence L_t(r) is nondecreasing in t, and each positive change contributes at most one new low sum for that residue. The same nonnegativity argument works with a fixed number of low valuations for all subsequent cutoffs t>=T.

There is at most one event in this octave for each j>=1 with p^j<=2^K: its valuation is i=K-ceil(log2(p^j)), with L=K-i-1=ceil(log2(p^j))-1 higher low valuations. Include w_K(t)=2^K as the terminal mesh; it lies in [a,pa) for these events a>T. The initial positive difference divided by the next weight is <=p-1, and the conditional higher old digits are independent uniform. By (4), the number of r with a positive change is <= C_p 2^K/sqrt(L+1). The sum over j is O_p(2^K sqrt(K)), since L+1>=j log2 p, and j<=K/log2 p.

For a closed window, only an event a that is itself smooth can add a new low choice. If exactly one of the two endpoints a,pa is selected, its low contribution is an old or a next strict encoding. If both are selected at a low valuation, compare to the old strict encoding of the same r: the old bit at that valuation is zero, and the initial increase is (p+1)a. All higher old digits remain independent uniform conditional on the lower digits and that old bit; there is at most one such extra low sum for each r at that event. If the difference coalesces, it gives an already-counted old low sum; otherwise use (4) with n0<=p+1. A high-valuation endpoint merely adds a bounded number of high contributions, as already counted. Thus all closed or strict sums with least term in the octave give O_p(2^K sqrt(K)) distinct integers, before imposing n<=X.

## 4. Transfer to an arbitrary X, elementary tail

Take Y to be the smallest dyadic integer >=16X/log2 X. For large X, Y<=32X/log2 X<=X and K=log2 Y>= (log2 X)/2, so X/Y<=K/4. Summing the octave bounds up to Y gives O_p(Y sqrt(log Y))=O_p(X/sqrt(log X)), including the finite t=1 window.

For a representation whose least term t>=Y, retain the low K valuations below Y=2^K, so its sum modulo Y comes entirely from the low terms. Their total is at least L_Y(r), by the monotonicity of canonical low encodings across all t>=Y and the nonnegative closed-endpoint comparison just proved. High terms are nonnegative and divisible by Y. Each weight in the cutoff-Y canonical encoding is >=Y, and for uniform r the K bits are independent fair bits. Hence n<=X forces the number of selected canonical bits to be <=X/Y<=K/4. Elementary Chebyshev (mean K/2, variance K/4) bounds the fraction of these residues by 4/K. Each residue occurs at most X/Y+1 times below X, so there are at most 4(X+Y)/K=O(X/log X) such integers. No large-deviation theorem is needed.

Combining the octave and tail bounds proves, for every fixed odd integer p>=3,

  R_{<p}(X) <= R_{<=p}(X) <<_p X/sqrt(log X).

The previously certified finite and all-cutoff lower bounds give the reverse order for the strict count. Thus the written result is

  R_{<p}(X) asymp_p X/sqrt(log X),
  R_{<=p}(X) asymp_p X/sqrt(log X).

In particular both densities are zero at the exact critical ratio. This does not claim an asymptotic constant.

## 5. Provenance and certification boundary

Wang, Dec 10 2026, https://aixiv.online/abs/2612.03575, accompanying paper.tex at https://github.com/vexpaer/justsomepaper/blob/erdos-845-smooth-sum-density-v2.2.1/papers/erdos-845-smooth-sum-density/paper.tex, proves/claims the critical carry recurrence and bounds with sqrt(log log X) loss. Sections 2--4 follow and independently restate that carry/octave strategy with the new sharp estimate from Section 1 and elementary Chebyshev tail. The new contribution proposed here is the spatial weighted charging bound for the averaging process. Exact-priority review remains pending.

Lean ChargeBudget.lean addresses the arithmetic delay, its truncated weighted floor budget, and finite weighted Cauchy-Schwarz. It does NOT by itself certify the averaging theorem or the sharp upper count; formalize the finite rational density energy identity, persistence, first-active assignment, near-origin mass and time-halving induction, followed by actual carry and counting transport. No sorry or custom axiom intended; exact-head CI is the arbiter.

Local Python rational arithmetic: 261 grid schedules (including 243 arbitrary five-step odd schedules normalized to min mesh 1), 3719 active boundary events, 7806 charged atom occurrences, 5000 dyadic budgets; normal and -O identical. These are finite controls, not an asymptotic proof. Removing oddness is a direct falsifier of the arithmetic delay implication; dropping monotonicity permits signed jumps, invalidating the squared-jump charging argument.
