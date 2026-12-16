# Novel free variants — 2026-12-12

Status: see [PROGRESS.md](PROGRESS.md) for the current implementation, sharp cube-width variant, explicit prime-indexed quasi-Sidon construction, duplicate kills and exact certification boundaries. The sections below preserve the original scan; their proposed mechanisms are not all kernel-certified or priority-certified. No parent conjecture is claimed resolved. Do not merge or submit to Palomar on this record. AI-assisted. No new licence is asserted.

## A. #840 compact quasi-Sidon sets without a linear Sidon core

For arbitrarily large k take t=floor(sqrt(k)) distinct primes p_i in (k,2k) (PNT). Let p be an odd prime between t and 2t, and use addresses b_i=2*p*i+(i*i mod p), i=0,...,t-1. They form a Sidon set: equality of two sums forces equality of index sums by base 2p, and equality of squares modulo p; hence equality of products modulo p and unordered pairs of indices. The address diameter is O(t^2).

Q=4*k^2+1, blocks B_i={1+Q*b_i+j*p_i:0<=j<k}, A=union B_i. Local pair sums are <Q, so address sums recover the unordered block pair. Across distinct blocks equality gives (j-j')p_i=(h'-h)p_j. Coprime prime steps >k and differences of magnitude <k force equality of indices. Therefore |A|=tk and choose(t,2)k^2 <= |A+A| <= choose(tk+1,2). Also max A=O(t^2 k^2). A Sidon subset has at most u elements per block with choose(u,2)<=k-1 by distinct positive differences. Thus its size is O(t sqrt(k))=o(|A|). This refutes linear Sidon extraction for quasi-Sidon families at quadratic ambient scale, not the extremal constant in #840. Exact wall: optimal-density versions. Equal-step falsifier: cross sums of {0,3,6} and {0,3,6} number five, not nine.

Sources: https://www.erdosproblems.com/840 ; https://erdosproblemaday.com/report/840 . Nearby classical Sidon address construction is not claimed new. Priority of the combined construction still needs a full search.

## B. #650 two-cut rank displacement, all profiles

Let D be distinct positive integer strides < N. In open (x,x+3N), split their union of multiples into L=(x,x+N], M=(x+N,x+2N], R=(x+2N,x+3N), with l,m,r marks. Each stride has consecutive crossing multiples at each cut; the two crossing pairs determine the stride by their differences, so the assignments into L x M and M x R are injective. Their middle indices i_a,j_a (0-based increasing rank) satisfy i_a<=j_a. Let s=|D|. Let J count nonzero rank jumps; J<=sum(j_a-i_a). The right occupied rank weight is at most r*T, where T=m(m-1)/2. The left occupied weight is at least l*T-(m-1)(lm-s). Hence 2J <= (l+r)m(m-1)-2(m-1)s. Zero-jump pairs are 3-term APs; their outer pair determines the stride, so the zero-jump count H<=lr. Since s=H+J,

2*m*s <= 2*l*r+(l+r)*m*(m-1).

When l=r and d=lm-s, this is m*d>=l*(m-l). If both products saturate and m>=2, the maximum stride must come from both (min L,max M) and (min M,max R), contradicting increasing middle rank; this kills saturation even when l>=m. Example l=r=2,m=5 implies s<=8. A boundary stride N is explicitly excluded and contributes at most one further divisor. No theorem about all f_3(m) is claimed. Exact wall: asymmetric nonsaturated profiles and actual Hall transport. Falsifier on dropping rank order: L={1}, M={2,3}, R={4}; abstract pairs of differences 1 and 2 saturate both products, but the stride 2 uses reversed middle ranks and is not a genuine divisibility history.

Prior: https://arxiv.org/abs/2603.28636 ; own PRs #99, #102, #103, #111. New fingerprint candidate is rank-displacement budget, not one more finite grid.

## C. #324 sharp quadratic local threshold

For f(x)=a*x^2+b*x+c with integers a>0,b,c, set k=2a/gcd(2a,a+b). Let H_f(N) be the smallest H>=0 admitting two distinct unordered pairs (allow repeated indices) in [N,N+H] with equal f-sums; infinity if none. Claim liminf H_f(N)/sqrt(N)=2 sqrt(k).

If input pair sums are equal, the equal f-sums force equal products and hence the same pair. Otherwise order sums s_1<s_2, difference h>0. Since f(x) is congruent to (a+b)x+c modulo 2a, k divides h. Writing pair differences D_1,D_2 gives a(D_1^2-D_2^2)=h(a(s_1+s_2)+2b). For sufficiently large N, a H^2>=k(4aN+2b).

For the matching family divide a,b by gcd(a,b). Then k=a if a,b odd, otherwise k=2a. C=(k^2+b*k/a)/2 is integral. Choose r_0,t_0 with r_0^2-t_0^2=C mod k: if k odd use r-t=1,r+t=C; if C odd solve 2r=C+1 mod k and take t=r-1. In the remaining case k=2u with u odd (if 4 divides k, a even,b odd implies C odd), solve mod u and choose both residues even mod 2. Fix t>0 in its residue and let r tend to infinity in its residue. Put N=(r^2-t^2-C)/k and H=2r+k. Outer pair (N,N+H) and inner pair (N+r+k-t,N+r+k+t) are four distinct indices in the interval for sufficiently large r. Direct expansion gives equal f-sums. N~r^2/k and H~2r, proving the sharp liminf. For x^2 the constant is 2sqrt(2); for x^2+x it is 2.

Nearby: https://www.erdosproblems.com/324 ; Garaev, Garayev, Konyagin, https://doi.org/10.1007/s10476-026-00184-y (2026), pure powers in short intervals. Full article and priority of the coefficient-dependent extension need review. No global polynomial Sidon conclusion.

## D. #322 three-cube collision scale — superseded by PROGRESS.md

Let H_3(N) be the least H for which two distinct unordered triples in [N,N+H] have equal sums of cubes. Claim 0<liminf H_3(N)/N^(1/3)<infinity. For H=o(sqrt(N)), expanding around N shows that a collision forces equal first offset moment, since 3N^2*|Delta_1| <= 9NH^2+3H^3. Then 3N Delta_2=-Delta_3. If Delta_2=0 then all three moments agree and Newton identities give identical multisets. Otherwise Delta_2 is nonzero even, so H^3>=2N. For H not o(sqrt(N)), the same positive liminf bound follows by restricting to any hypothetical bounded H/N^(1/3) subsequence.

For t=1 mod 126 and t sufficiently large, take offsets U=(1,4t-5,5t+4), V=(t,2t,6t). Their first moments agree, Delta_2=42, Delta_3=-36t^3+60t^2+540t-60. Let N=-Delta_3/126, a positive integer, H=6t. Exact expansion gives a collision, with N~(2/7)t^3. Upper liminf constant <=6*(7/2)^(1/3). Exact wall: sharpen constant or describe collision frequency; not an answer to global #322. Nearby #323 near-diagonal work: https://aixiv.online/problems/erdos-323 .

## E. Other candidate first theorems (priority pending)

#25: finite shared core and bounded CRT components. Let q_i distinct increasing, arbitrary residues a_i, activate at n>=q_i. Suppose some L>=1 makes gcd graph on q_i/gcd(q_i,L) have components of size <=K. Condition on n mod L. Compatible class i becomes a single class modulo the reduced modulus; different components are independent by CRT. For each residue r, product of component survival probabilities is the candidate density. If product zero finite truncations force zero. If positive, sum of component hit probabilities converges; since each component has <=K vertices, sum of compatible 1/q_i converges. Activation gives tail count <=X sum 1/q_i, proving natural density. Average over L residues. Related Chojecki pairwise-coprime and summable results: https://www.ulam.ai/research/erdos25.pdf . Check bounded-block literature before claim.

#123: fixed ratio C>1, distinct 2,3,5-smooth summands. For every eps>0 the number of n<=X admitting such a representation using <=(1-eps) log X/log log X terms is o(X) (assuming 0<eps<1). Any snug support lies in some [2^j,2C*2^j]; there are O(log X) windows, each O(log^2 X) candidates (fix exponents of 3 and 5). Binomial bound gives X^(1-eps+o(1)) possible supports. No representation existence asserted. Nearby work https://www.erdosproblems.com/123 ; https://aixiv.online/problems?erdos=1 .

#327: for every even lambda>0, every residue r mod M contains distinct forbidden a,b with a+b | lambda*a*b arbitrarily far out. Take v=1+2M, a=(M+1)k with k=r mod M, b=v*a. Quantitative: restrict a to (X/v^2,X/v], then pairs disjoint, so within that progression the asymptotic relative missing fraction is >=(v-1)/((M+1)*v^2). For odd lambda, a periodic nonempty admissible set must consist of odd classes (for M even and r even, or M odd, choose v=1+M,a=(M+2)k with (M+2)k=r mod M). Every odd subset admissible. No globally optimal density claimed. Sawin already refutes o(N) for lambda=2: https://arxiv.org/abs/2607.15419 ; smooth-rough upper bound mechanism already Li, https://www.erdosproblems.com/forum/thread/327 .

#155: let F(N) be max Sidon cardinality. For t>=1, k<=t(t+1), F(N)>=t+1, prove F(N+k)<=F(N)+t. If an extremizer has <=2t+1 marks, trivial. Otherwise, two disjoint endpoint strips of t+1 marks each cannot both have diameter <k: together their t(t+1) distinct positive differences would fit in [1,k-1]. Delete t marks from the wide end and translate into [1,N]. Exact wall: t=1,k>=3 and sharper general increment bound. Likely classical, do not submit without priority check.

#320: exact carry-fiber count, one prime p. For finite denominator set D with p-adic valuation <=1, let L=lcm stripped denominators. Let X be integer subset sums of L/d for p-not-dividing d; Y be integer subset sums of L/(d/p) for p-dividing d. Scale all reciprocal sums by pL. For residue r mod p, Y_r={(y-r)/p:y in Y,y=r mod p}. Exact number of distinct sums = sum_r |X+Y_r|. Carry-free private-prime factorization is old; only keep if a nontrivial new carry bound emerges. Sources https://www.erdosproblems.com/320 ; https://arxiv.org/abs/2509.10030 .

#41: for a B3 set A, disjoint U,V subsets, the map (unordered pair from U, member of V) to u+u'-v is injective by 3-sum uniqueness, including repeated u. If U,V each lie in intervals of length h (diameter <=h), then choose(|U|+1,2)*|V|<=3h+1. Classical signed-sum mechanism, only retain for a genuinely sharper two-window stability theorem with positive uniform saving. https://www.erdosproblems.com/41 .

## Kill list
#460 period variance already own PR #29; density-one result Li arXiv:2606.17955. #650 c=2 solved van Doorn-Li-Tang; c=3 nine and ten already own work. #49 Tao's asymptotic and recent aiXiv restricted cofactors, not repackage. #327 smooth/rough bounds already Li; second question Sawin. #123 snug antichain elementary proof already own PR #99. FC sorry does not establish novelty. Palomar, Hexagon, aiXiv, arXiv and conjectures.io searches are screening, not exhaustive priority clearance.

## Verification
check.py was replayed with python and python -O: 24,549 two-cut actual cases (11,645 balanced); 1,111 coprime quadratic coefficient pairs; four compact quasi-Sidon examples; four three-cube identities. These are regression checks, not proof. Core.lean is a proposed arithmetic spine only. Full finite combinatorial formalization, exact-head build, standard-axiom log and independent review remain required. No custom axioms/sorry intended; no kernel certification asserted until CI.
