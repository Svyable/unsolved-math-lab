# Transition-scale cyclic defect law at hypothetical Sidon saturation

2026-12-10. Independent continuation of PR #40 at 4b03aaf06818ad84dd3a3f69f624a9e380bf6ff5. Uses the written boundary-renewal inverse theorem and Umaru energy inequality, not a claim that extremizers exist. Written proof with executed exact finite sampling replay; no Lean certification, historical novelty claim, improved universal #30 coefficient, or bounty submission.

## 1. Exact target

Let N=v=m(m-1)+1 tend to infinity along a hypothetical sequence of ordinary integer Sidon sets A in [0,v-1] with

    k=|A|=sqrt(N)+(gamma+o(1))N^(1/4)
         =m+(gamma+o(1))sqrt(m), gamma=2sqrt(2)/3.

Write T=floor(sqrt(2)N^(3/4)). The existing BOUNDARY-RENEWAL-INVERSE.md gives the empirical endpoint measures

    mu_L=(N/(kT)) sum_{a in A} delta_(a/T),
    mu_R=(N/(kT)) sum_{a in A} delta_((v-1-a)/T),

both converging vaguely to nu=(1/2)dU, where U is the renewal function for the uniform [0,1] distribution. It also gives disjoint microscopic clusters L,R of (1/sqrt(2)+o(1))sqrt(m) marks each, in end strips of width o(T). Let M=A minus (L union R), K=|M|=m+O(sqrt(m)), and d=k-m=(gamma+o(1))sqrt(m).

For a Sidon set B read in [0,v-1], define the positive integer difference set Delta(B), and for 1<=h<=(v-1)/2 define

    C_B(h)=# {j<=h: v-j in Delta(B)},
    L_B(h)=# {j<=h: j not in Delta(B)},
    P_B(h)=# {j<=h: j and v-j in Delta(B)},
    Z_B(h)=# {j<=h: neither j nor v-j in Delta(B)}.

Here j ranges over positive integers. Exact identities: P_B-Z_B=C_B-L_B, Z_B<=L_B, P_B<=C_B. At |B|=m, the global counts P_B((v-1)/2) and Z_B((v-1)/2) agree.

**Theorem candidate:** There exists a single choice of d deleted middle points at each N such that the matched-cardinality B=A minus those points retains L,R and, for EVERY fixed 0<s<1,

    P_B(floor(sT))/m -> (1+s) exp(s)/2,
    Z_B(floor(sT))/m -> 8s/3.                              (1)

Convergence is uniform on every compact subinterval of (0,1). This extends the microscopic escape law of PR #40 to the transition scale T. It is an implication conditional on benchmark saturation, not an unconditional construction.

## 2. Saturation forces almost all short slots to be filled

The source is the precise weighted norm in the prior inverse theorem, also available in https://github.com/hhmm-umr/finite-sidon-upper-bound/tree/d0fed5e . For radius r in [0,1], the continuous windows have length rT; integrate their squared occupancy with 4r dr and the unscaled spatial variable. The diagonal term is (4/3)kT. An occupied positive difference j<T contributes exactly

    8T integral_(j/T)^1 r(r-j/T) dr
       = 8T[1/3-(j/T)/2+(j/T)^3/6].

This follows by counting the overlap of the two length-rT intervals, with a factor two for the two pair orders. Each positive difference occurs at most once by integer Sidon uniqueness. Consequently the difference between the complete positive-distance energy bound and the actual squared norm is exactly the sum of the displayed weights over missing j<T. Summing over all possible j recovers the upper bound T^2+(4/3)(k-1)T+1/3 used in the inverse theorem.

The squared projection lower bound is k^2 T^2/(N-1+(2/3)T+o(T)); at the specified gamma its difference from the upper bound is o(N^(5/4))=o(mT), by the same coefficient cancellation in the inverse theorem. For fixed s<1, each weight with j<=floor(sT) is at least T times a positive constant depending only on s. Thus

    L_A(floor(sT))=o(m),     #short pairs of A=h-o(m).       (2)

This argument does not claim (2) at s=1: the weight vanishes at the endpoint. It also does not transfer the result to HZ saturation at a different coefficient.

## 3. The renewal law fixes the long seam spectrum

For s in (0,1), the renewal cumulative U(x)=exp(x) on 0<=x<1 (the simplex-volume formula for sums of uniforms, or the renewal equation). Thus on that interval nu has atom 1/2 at zero and density exp(x)/2 on positive x. Product-measure convergence follows from vague convergence and bounded masses on compact intervals; continuous compactly supported products approximate continuous tests of two variables. The set x,y>=0, x+y<=s is a continuity set of nu times nu for s>0: the only atomic pair is (0,0). We can therefore count pairs with ordinary distance at least v-h via the offset sum x+y<= (h-1)/T, where x=a/T and y=(v-1-b)/T. The shift by 1/T has no effect at continuity points. For h<T=o(v), these pairs necessarily have a<b and each yields a distinct difference. Since (kT/N)^2/m -> 2, this gives

    C_A(floor(sT))/m -> 2 (nu*nu)([0,s]).

Compute the convolution: atom-atom contributes 1/4, the two atom-density terms contribute (exp(s)-1)/2, and density-density contributes integral_0^s t exp(t) dt/4. Hence

    2(nu*nu)([0,s])=(1+s) exp(s)/2.                        (3)

By (2), only o(m) of these long slots lack their short counterpart. So P_A(h)=C_A(h)-o(m), Z_A(h)=o(m) at this scale. The limiting curve has right limit 1/2 as s tends to zero, reflecting the microscopic seam cluster; at the literal h=0 the finite counts are zero.

## 4. A uniformly local degree bound

For all intervals of O(T) integer positions, the number of A marks is O(sqrt(m)), uniformly in position. To prove it, consider a linear window of W=ceil(4T) positions, extending A by zero. Sidon gives exact upper bound sum X^2<=kW+W(W-1), and centered variance <= that bound minus k^2 W^2/(N+W-1). This is O(mW) since k=m+O(sqrt(m)), W=Theta(m^(3/2)); the centering correction differs from W^2 by O(mW). Every interval of length <=2T is contained in >=W-2T+1 of these windows (if it intersects [0,N-1], use the actual truncated interval). The mean kW/(N+W-1)=O(sqrt(m)); therefore an occupancy l above the mean contributes (l-mean)^2 on each containing window, implying l=O(sqrt(m)). Larger fixed multiples of T use proportionately enlarged windows. In particular every vertex in the graph of pairs of A at distance <=h<=T has degree O(sqrt(m)). This uses only size and Sidon uniqueness, not the inverse theorem.

## 5. Random cardinality trim; deterministic existence

Choose a uniform d-subset Q of M and let B=A minus Q. The same random deletion works across all scales below; we do not select a separate arbitrary B for each s.

Fix s in (0,1), h=floor(sT). Let G be the short-pair graph of A, with edges exactly those pairs whose positive ordinary distance is <=h. Let D_x be its degree at x in M. Define the random variables S=sum_{x in Q} D_x and I=# edges having both endpoints in Q. Since Sidon maps every edge to a different integer distance, exactly S-I short slots are lost:

    L_B(h)=L_A(h)+S-I.                                    (4)

Only O(m) incidences in G touch L union R, by the degree bound and |L union R|=O(sqrt(m)). Thus sum_{x in M}D_x=2h+O(m), using (2). Uniform sampling without replacement gives

    E S=(d/K) sum D_x=(2 gamma sqrt(2) s+o(1))m
                         =(8s/3+o(1))m,
    Var S <= d (max D_x)^2=O(m^(3/2))=o(m^2).

For the variance formula, if K>=2 write population variance Vpop=K^(-1)sum(D_x-mean)^2; the covariance of two distinct sampled values is -Vpop/(K-1), so Var S=d(K-d)Vpop/(K-1)<=d max D_x^2 for d>=1 (d=0 gives zero). The expected I equals d(d-1)/(K(K-1)) times the number of G edges internal to M, and is O(sqrt(m)), since |G|<=h=O(m^(3/2)). Chebyshev and Markov give S/m -> 8s/3 and I/m -> 0 in probability. Thus L_B(h)/m -> 8s/3 in probability.

The number of long pairs C_A(h) is O(m) by (3), and each pair has probability <=2d/K=O(m^(-1/2)) of being lost. Their expected loss is O(sqrt(m)), hence C_B(h)/m has the same limit as C_A(h) in probability. Also, among the O(m) original long classes, at most L_A(h)=o(m) have no original short pair. Every other such class has one short pair and loses it with probability <=2d/K. The expected number of these new losses is O(sqrt(m)). Therefore the number of classes with present long slot and missing short slot in B is o(m) in probability. Equivalently, both C_B(h)-P_B(h) and L_B(h)-Z_B(h) are o(m) in probability. Combining with (3) and (4) proves (1) in probability for each fixed s.

To obtain one deterministic trim for every s, take a countable dense sequence s_1,s_2,... in (0,1). For each positive integer J, a finite union bound shows that for all sufficiently large m there exists a trim satisfying all first J limits within 1/J for both counts. Choose increasing thresholds for J and a trim at each m for the largest J allowed, with J capped by m to make the selection finite. Then J tends to infinity. This yields the limits for the dense set. Monotonicity of P_B(h) and Z_B(h), continuity of both limiting functions on (0,1), and sandwiching between dense grid points prove (1) for every fixed s and uniformity on compact subintervals. This is a deterministic existence statement, not an algorithmic claim about a particular trim.

## 6. Consequences: sign reversals and sharper global budget

Define f(s)=(1+s)exp(s)/2-8s/3. Then (P_B-Z_B)/m -> f(s). Its derivative is (2+s)exp(s)/2-8/3, and f''(s)=(3+s)exp(s)/2>0, so f is strictly convex. Exact rational exponential bounds give the following signs and approximate values:

    s=1/4     f=+0.135849218763...
    s=1/2     f=-0.096792380308...
    s=3/4     f=-0.14762498546...
    s=99/100  f=+0.0377782999...

Hence f has exactly two zeros in (0,1), not merely a qualitative outward migration of missing classes. For the chosen trim the annulus T/4<j<=T/2 contains at least (0.2326-o(1))m MORE missing than duplicated classes, while 3T/4<j<=0.99T contains at least (0.1854-o(1))m MORE duplicated than missing classes. The global balance is still zero. These are signed count constraints, not a claim of disjoint locations of every individual class.

Let s increase to 1 from below in (1). Monotonicity gives

    liminf P_B((v-1)/2)/m = liminf Z_B((v-1)/2)/m >= e.

This improves the prior lower bound 1/2 to e for this particular matched-cardinality trimming of a hypothetical saturator. It does not give an upper bound for an arbitrary near-extremal B. Missing classes escape every o(T) scale (PR #40), but reappear at fixed positive fractions of T at exactly the stated rate. The result does not require any particular perfect core, and cannot be used to contradict the exact balance: the balance refers to all classes up to (v-1)/2, not just the smoothing range.

The next gate is now more explicit: exclude the simultaneous realization of this two-sign-transition spectrum by a matched-cardinality Sidon set that extends to a benchmark-saturating A with the renewal endpoint measures. A mere proof of macroscopic cyclic defects, or a proof that microscopic short holes are scarce, is consistent with the law. No contradiction has been obtained. The result is conditional on the existing written inverse theorem and the sharp Umaru energy setup, which remain to be formally certified in the connected dependency closure. No new coefficient or solved #30 claim.

## 7. Exact finite replay

Run python3 transition-replay.py (Python stdlib). Exhausts all integer Sidon subsets of [0,6] and [0,12], every h up to half the modulus, every end strip width w<=h, and every possible trim size and subset of the remaining middle. Checks the finite loss identity, signed defect identity, first and second sampling moments, expected internal-deletion count, and union-bound estimates on long-slot losses and short counterpart losses. The finite graph is tested without an asymptotic saturation assumption. Observed output:

    {'trim identities': 68265, 'sampling moment cases': 40767}

In addition the exact rational exponential sign tests in the companion script use 12 terms after the constant term of the Taylor series plus the geometric bound on the positive tail. They establish the sign comparisons independent of floating-point approximations. No Lean/lake installed in this runtime; no formal build or axiom audit performed. The analytic theorem is written and the finite replay does not certify it.
