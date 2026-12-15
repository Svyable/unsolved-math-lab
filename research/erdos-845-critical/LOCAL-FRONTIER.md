# Local frontier beyond one-weight gaps (written proof)

Fix odd p>=3. Let k=k(t), C(t) and B_t be the strict critical window from LOCAL-RESIDUES.md. We strengthen two aspects of the local result separately. All arguments here are written only, not Lean certificates.

## A. Population in each small dyadic residue class

Choose t with C(t)<=2X<C(t+1); then X-C(t)/2 in [0,2pt), k~log X, t~_p X/log X, and for large k C(t)>4X/3. Fix any d<=floor(sqrt k), any residue r modulo 2^d, and the unique reserved low-column digits with that residue. Let A be their sum and B their full weight sum. The M=k-d remaining weights have sum S=C(t)-B. The required tail target Y=X-A satisfies

    |Y-S/2| <= 2pt + dpt/2.

For sufficiently large k, Y is strictly between zero and S. Choose a uniform random permutation of the M remaining weights, and let its first crossing of Y be the selected tail subset. Every crossing sum is in [Y,Y+pt). Let m_- = floor(M/2)-ceil(8p sqrt k), m_+ = ceil(M/2)+ceil(8p sqrt k). For large k both are valid indices. The expected prefix sum at size m is mS/M, and S/M>=t; therefore the two expected prefix sums lie on opposite sides of Y by at least 4pt sqrt k. Sampling without replacement has variance <=k(pt)^2: each term has variance bounded by (pt)^2, and pairwise covariance is -population_variance/(M-1). Chebyshev and union bound give probability at least 7/8 (in particular 1/2) of crossing at a size in [m_-,m_+].

A specified crossing subset of size m has probability at most 1/binom(M,m) of being the prefix at that size. By Stirling, throughout the central band binom(M,m)>=c_p 2^M/sqrt k. Consequently there are >=c'_p 2^(k-d)/sqrt k distinct crossing subsets. They give distinct ordinary sums by the full binary injection and all have the same fixed residue modulo 2^d. The same t and interval [X,X+pt) work for all such d and r. Hence uniformly for d<=c sqrt(log X), every residue has

    #([X,X+C_p X/log X) intersect R_p intersect (r+2^d Z))
       >= c_p X / (2^d (log X)^(3/2)).

At d=0 this gives the local population theorem in LOCAL-RESIDUES.md. This is a stronger uniform equidistribution-style lower bound, not an asymptotic equidistribution claim.

## B. Log-log improvement in maximum gaps, including congruence constraints

For sufficiently large k, choose the same centered window t. Write alpha=log_p 2, irrational because p is odd. For all low columns with 2^i<=t, the log-phase log_p(w_i/t) is the fractional part of i alpha-log_p t. The extra high columns are O_p(1). These phases are uniformly distributed even after deleting a prefix of d<=epsilon_p k columns. We need two explicit consequences.

1. For each fixed phase interval of positive length, a positive fraction of the remaining low columns lie in it, uniformly over t and d<=epsilon_p k. This follows from the elementary uniform-in-start equidistribution of irrational rotations (geometric-series bound on nonconstant trigonometric monomials, then interval approximation).
2. The largest gap between the remaining phases, including endpoint gaps, is O_p(1/log k). Proof: for M comparable to k, use Dirichlet approximation to find coprime a,q, 1<=q<=M, |q alpha-a|<=1/M (reduce the fraction if necessary). For sufficiently large M the integers 2^q and p^a are distinct, positive and have ratio between 1/2 and 2, so |q alpha-a|>=c_p 2^(-q) by the mean value theorem and |2^q-p^a|>=1. Thus q>=c log M. The first q consecutive orbit phases are each within 1/M of their equally-spaced rational-rotation counterparts. They form a net on the circle with maximum gap <=1/q+2/M=O_p(1/log k), for any starting phase. Choose M no larger than the number of remaining low columns. Exponentiating on [0,1] transfers the bound to the sorted remaining weights, giving consecutive weight gaps O_p(t/log k). The high columns can only fill internal gaps; their endpoint excursions are also bounded by the low-column endpoint net.

Let the tail weights be sorted v_1<=...<=v_M and take m=floor(M/2). Its smallest and largest possible m-subset sums are a_-=sum of the m smallest and a_+=sum of the m largest. Uniform equidistribution guarantees at least c_p k weights near t and at least c_p k near pt (choose two fixed separated subintervals). Thus a_+-a_->=c'_p k t. Moreover their midpoint is S/2 when M is even and differs from S/2 by at most pt/2 when M is odd. For any reserved prefix of size d<=epsilon_p k, |Y-S/2|<=2pt+dpt/2 as in A. Choose epsilon_p>0 sufficiently small in terms of p. For large k, a_-<=Y<=a_+ uniformly in the residue.

There is a monotone path from the m smallest indices to the m largest, by repeatedly swapping a selected index i for unselected i+1 (if no adjacent 10 pattern remains, the subset is already the m largest). Each step increases the sum by at most max(v_(i+1)-v_i)=O_p(t/log k). The first crossing of Y therefore yields a tail sum within this bound of Y, preserving all d reserved residue bits. Consequently for all large X a *single* interval

    [X, X + C_p X/(log X log log X)]

contains a critical represented integer in every residue class modulo 2^d, for d<=c_p log X (with suitable smaller c_p>0). This proves a log-log improvement over the elementary gap bound, independent of any upper-density proof. No asymptotic constant or optimality asserted. The proof depends on quantitative Dirichlet approximation, a simple exponential lower bound for a linear form in two logarithms, and uniform fixed-interval equidistribution; all those analytic transports remain unformalized.

No additional claims of research priority; exact prior-art audit required. The previous candidate Lean theorem certifies only the one-weight interval scale and not either strengthening here.
