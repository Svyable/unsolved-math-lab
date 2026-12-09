# Covering reserve: genuine seed-maximal gaps at the squared reciprocal-density scale

**Status: written analytic proof, self-checked; not Lean-checked or independently refereed. No solution or novelty claim.** Research only. No finite numerical witness or computational evidence is asserted. This is a lower bound on actual next-term gaps, and on the error required in the proposed lower-only finite sieve. It does not bound the height of the constructed seeds.

Inputs: [pinned referee audit, Section 2 (realization of arbitrary admissible profiles with specified final tuple)](https://github.com/Svyable/unsolved-math-lab/blob/b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857/research/erdos-1103-next-term-gap/REFEREE-GAP.md), [PANDEY-TAIL-TRANSFER.md](PANDEY-TAIL-TRANSFER.md) (cutoff Y), [BLOCK-DUAL-BARRIER.md](BLOCK-DUAL-BARRIER.md) (distinct proof-budget obstruction).

## 1. Proposition

Let k be a positive integer, F=k+1, w=4F. For each odd prime p<=w define

    n_p=p^2, r_p=min(k,(p^2-1)/2),
    mu_p=1-(r_p+1)/p^2,
    mu=prod_(3<=p<=w) mu_p.

All products indexed by p are over primes. This is the minimum possible odd-prime finite-sieve density through w: each admissible seed's residue image contains no zero or opposite pair, so has cardinality <=r_p, and simultaneous equality is attainable by the profile-realization lemma.

Fix any absolute K>=1, and put Y=ceil(K F/mu). For all sufficiently large k (threshold may depend on K), there exists a genuine positive k-element seed A with all pair sums including diagonals squarefree, common mod-4 class 1, and saturated-as-possible residue image cardinality r_p at every odd p<=w, with maximum M=max A, such that

    H=floor(kY/(8 mu log Y)),
    S_Y(M,H)=0.

Here S_Y(X,H) counts integers x in (X,X+H] in the seed's common mod-4 class, avoiding 0 and the negatives of the seed's residues at each odd prime p<=Y. In particular no legal extension occurs in (M,M+H], and the least legal extension L(A) satisfies L(A)-M>H. The existence of a legal extension follows from the known every-seed theorem, or the fixed finite profile realization argument with one additional row and no new prescribed primes.

Consequently the gap is at least order kY/(mu log Y), equivalently order K k^2/(mu^2 log Y) for fixed K. The bad window begins at the actual maximum, not a freely chosen CRT phase outside the seed.

## 2. Exact local distinguished-maximum calculation

For a fixed odd p<=w write n=p^2, h=(n-1)/2, r=min(k,h). Choose T uniformly among all size-r subsets of Z/nZ which contain no zero and no opposite pair, then m uniformly in T. Equivalently first choose m uniformly among the n-1 nonzero residues; choose r-1 of the other h-1 opposite pairs uniformly; choose one sign in each selected pair independently and uniformly. This equivalence follows by counting or symmetry: every admissible (T,m) has equal probability.

For j not divisible by n, the two choices m=-j and m=-j/2 (inverse of 2 modulo n) are distinct and nonzero. In either case m+j is forbidden: respectively zero or -m. For each other m, m+j is nonzero and belongs to neither m nor -m. Its opposite pair is selected with probability (r-1)/(h-1), and its negative is selected with conditional probability 1/2. Hence

    Pr(m+j avoids {0} union (-T))
      = (n-3)/(n-1) * [1-(r-1)/(n-3)]
      = (n-r-2)/(n-1)
      = mu_p - (r+1)/(n(n-1))
      <= mu_p.

If n divides j, the candidate is m and is always legal, since T is admissible. This holds exactly, including composite modulus n=p^2 and r=1.

## 3. Average over profiles with a compatible seed maximum

Independently choose (T_p,m_p) as above for all odd primes p<=w. Prescribe M=1 mod 4. Any possible legal offset j=x-M must be a positive multiple of 4. For j<=H with 4|j the probability that the offset passes all odd primes through w is at most

    mu prod_(p<=w, p odd, p^2|j) mu_p^(-1).

Let U denote the set of surviving offsets after these tests. By linearity of expectation and expansion of the finite product,

    E|U|
    <= mu sum_(j<=H,4|j) prod_(p^2|j) (1+(mu_p^(-1)-1))
    <= (H mu/4) prod_(3<=p<=w) (1+(mu_p^(-1)-1)/p^2).

The second inequality follows by expanding over squarefree products d of the odd primes; the count of j divisible by 4d^2 is floor(H/(4d^2))<=H/(4d^2). All coefficients are nonnegative, so this bound requires no signed rounding estimates.

Because mu_p >=4/9, we have mu_p^(-1)-1<=5/4. Also sum_(p odd) p^(-2)<=sum_(n>=3) n^(-2)<=1/2. Therefore the last product is <=exp(5/8)<2. In particular there is a deterministic choice of (T_p,m_p) for which

    |U|<=H mu/2.

There is no assumption of stochastic independence of offset survival events. Independence was used only across primes for each fixed offset, then linearity of expectation.

## 4. Spend the reserve primes

Standard prime counting gives log(mu^(-1))=Theta(sqrt(k)/log(k+2)): the upper bound follows by splitting at z=ceil(sqrt(2F)) and using mu_p>=4/9, g_p<=F/p^2 above z; the lower bound follows from the band z<p<=2z, whose forbidden densities are >=1/18 and whose prime count is Theta(sqrt(k)/log k).

In particular Y grows faster than every fixed power of k; Y/2>w for large k. Also

    H/Y^2 <= k/(8 mu Y log Y) <= 1/(8 K log Y),

so H<=Y^2/16 for sufficiently large k. For each prime p in (Y/2,Y] we then have 2+2H<p^2. By the prime number theorem, the number of such primes is >=Y/(4 log Y) for sufficiently large Y. Since k-1>=k/2 for k>=2, these primes have total capacity of at least kY/(8 log Y) offsets if each prime handles at most k-1. Our chosen survivors number at most

    |U| <= H mu/2 <= kY/(16 log Y),

less than that capacity.

Partition U into batches U_p of size at most k-1 indexed by primes Y/2<p<=Y, allowing empty batches. At each such prime prescribe the residue set and distinguished maximum residue

    T_p={1} union {-(1+j) mod p^2 : j in U_p},
    m_p=1.

These are admissible profiles of size <=k. Indeed, the offsets are distinct positive integers <=H, and 2+2H<p^2. Thus the negative residues are nonzero, distinct, and none is opposite 1; two such negative residues cannot be opposite because 2+j+j' is strictly between zero and p^2. They also cannot equal 1 because 2+j<p^2. For each assigned j, m_p+j=1+j belongs to -T_p, so the offset is killed by this prime.

There is no requirement to prescribe residues at the unassigned primes w<p<=Y/2. Any additional restrictions there can only remove candidates.

## 5. Realize the seed, including its maximum phase

The profiles at the odd primes through w and the reserve primes near Y are all nonempty, of cardinality <=k, with no zero and no opposite pair. In each column the specified m_p belongs to T_p. Apply Section 2 of the pinned referee audit: choose k rows of allowed tuples surjectively in every column with distinguished tuple (m_p) as the final row, common residue 1 mod 4, and realize rows successively by CRT plus an elementary tail-density argument. This produces a genuine squarefree-sum seed with M its final row, attaining each prescribed profile exactly.

For this A, the surviving offsets after the odd primes through w and mod 4 are exactly U. Every j in U is killed by its assigned prime in (Y/2,Y]. Consequently S_Y(M,H)=0. All other offsets in the window already fail at primes <=w or modulo 4. This establishes the proposition. QED.

## 6. Quantitative consequence for the lower-only conjecture

The conjecture in PANDEY-TAIL-TRANSFER.md asks for

    S_Y(X,H) >= H mu/8 - E(k)

uniformly over genuine seeds, X>=M and H>=1, with E(k)=exp(O(sqrt(k)/log(k+2))). Applying it to the constructed seed at X=M forces

    E(k) >= H mu/8 >= kY/(128 log Y)

for sufficiently large k (absorbing the floor). Thus the error must be at least on the reciprocal-density exponential scale, and the guaranteed window length E/mu must be at least on the squared reciprocal-density scale, up to polynomial factors. This is a necessary loss in this particular lower-only reduction, not the exp(Omega(sqrt(k))) obstruction of the block-dual proof architecture. The target allows a fixed but unspecified constant in the exponent and therefore remains entirely compatible with this lower bound.

For the exact leading constant, the PNT and a Riemann-sum argument give, with rho(k)=sqrt(k)/log(k+2),

    -log mu = (4 log(1+sqrt(2))+o(1)) rho(k).

Indeed, scale primes p=t sqrt(k). On each compact interval away from zero the local log factor tends uniformly to f(t)=-log(1-min(1/2,1/t^2)), and the normalized prime counting measure tends to 2 dt when divided by rho(k). The contribution from p<=epsilon sqrt(k) is O(epsilon rho(k)) for fixed epsilon>0 as k grows, since the log factors are bounded by log(9/4) and the prime counting bound applies. The tail p>=R sqrt(k) contributes O(rho(k)/R) by partial summation of F/p^2, for fixed R>2. Extending the integral to (0,infinity) is therefore justified. Integration by parts gives

    integral_0^infinity f(t) dt = 2 log(1+sqrt(2)).

For t<=sqrt(2), f=log 2; above sqrt(2), f'=-2/[t(t^2-1)], and the boundary term cancels the first integral. The cutoff w=4F tends to infinity in the scaled variable, so does not affect this leading term.

Hence our constructed H satisfies

    log H = (8 log(1+sqrt(2))+o(1)) rho(k),

and the necessary error E has

    log E >= (4 log(1+sqrt(2))+o(1)) rho(k).

The first constant is about 7.05, the second about 3.53. These are analytic asymptotic statements, not numerical experiments.

## 7. Limitations and next attack

* The realization lemma does not bound M in terms of k at a useful scale. The constructed seeds may be extremely high because many prime-square profiles are prescribed. No conclusion against the original bound exp(O(rho(k)))(1+M^theta) follows.
* The lower-only sieve conjecture survives: its unspecified constant in E can exceed the necessary leading constant. This result supplies a benchmark any such proof must accommodate even at the seed maximum.
* The construction exploits the reserve near the density-dependent cutoff Y. It does not prove the same obstruction for a sieve cut off at w=O(k), nor for the stronger simultaneous saturation update.
* The next productive comparison is to quantify the tradeoff between the cutoff Y, how many surviving offsets can be covered by its reserve primes, and the height cost of realizing those profiles. Bounding or bypassing that height cost is a separate problem. No claim that the construction is extremal.
* No actual finite numeric seed or window is asserted, so no computational replay is required. No Lean work, upstream PR, solution or priority claim.
