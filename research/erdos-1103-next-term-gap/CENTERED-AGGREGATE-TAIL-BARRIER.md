# Centered aggregate-tail resonance

Status: **written proof**, not formally verified or externally refereed. Follow-up to CONDITIONED-FOURIER-BARRIER.md, SHORT-MODULUS-DUAL-BARRIER.md and DENSITY-ADAPTIVE-TAIL-TRANSFER.md. No upstream PR or solution claim.

## Proposition

Let K=k+1, z=ceil(sqrt(2K)), w=4K, B={p prime:z<p<=2z}, n=|B| and Q=prod_{p in B} p^2. Assume k>=16 and B nonempty. Choose a prime w<q<2w (Bertrand). Let L=4 and b=1, or L=W=prod_{p<=z} p^2 and b=1. In the former case P consists of all odd primes <=w; in the latter P consists of z<p<=w. There is a genuine size-k positive seed A, all pair sums squarefree, such that the following holds.

Write F_p={0} union (-A mod p^2), g_p=|F_p|/p^2, Pi=prod_{z<p<=w}(1-g_p), Y=ceil(32K/Pi), and C={r prime:w<r<=Y}. In the t coordinate x=b+Lt let h_p(t)=1_{x mod p^2 in F_p} and f(t)=prod_{p in P}(1-h_p(t)). The chosen mod-4 or W progression is legal at its fixed primes. Define two tail observables and their exact CRT means:

    h_inc = sum_{r in C} h_r,          beta_inc = sum_{r in C} g_r,
    h_union = 1-prod_{r in C}(1-h_r),  beta_union = 1-prod_{r in C}(1-g_r).

For either observable write S_N(u)=sum_{j=1}^N f(u+j), T_N(u)=sum_{j=1}^N f(u+j)h(u+j) and E_N(u)=T_N(u)-beta S_N(u). Put Q*=Q q^2 and c=e^(-2)/(64 pi^2).

For every integer 1<=N<=floor(Q*/2) there are phases u_+,u_- with physical interval starts b+Lu_± >= M=max A such that

    E_N(u_+) >= c N (6pi)^(-n)/K,
    E_N(u_-) <= -c N (6pi)^(-n)/K.

The same seed works for both observables (the extremal phases need not agree). For N=floor(Q*/2), the lower bound on the magnitude is exp(Omega(sqrt(k))). For any fixed C0>0, taking N=ceil(K exp((C0+log(6pi)+2)n)) also exceeds exp(C0 n) for sufficiently large k, and N<=Q*/2. In the L=4 case the physical interval length LN is on the target exponential scale. Thus a translation-uniform pure additive error exp(O(sqrt(k)/log(k+2))) is impossible even for the aggregate near-tail discrepancy centered by the *actual* core count. This is not a refutation of an upper bound T_N<=c0 S_N+exp(O(n)) for a fixed c0>beta (e.g. 1/2).

## Proof

For each p in B union {q}, let a_p=(Q*/p^2)^(-1) mod p^2. Prescribe the seed image

    R_p={-L a_p^(-1) j mod p^2 : 1<=j<=k}.

These are distinct, nonzero and have no opposite pair, since p^2>2k. At all other odd primes <=w prescribe the singleton {1}. These prescriptions determine Pi and Y, with Y>=32K>q. At all remaining primes in C prescribe singleton {1}. Prescribe the common residue 1 mod 4. The finite-profile realization lemma in REFEREE-GAP.md §2 (pinned at b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857) gives A. All fixed small primes are legal in the L=W case. The construction fixes all relevant profiles before realizing the seed.

Let T=prod_{p in P union C} p^2. Use normalized Fourier coefficients on Z/TZ, writing characters by rational frequency modulo 1. The affine coordinate b+Lt is invertible at every p in P union C. By CRT the character of frequency 1/Q* has local frequencies a_p at p in B union {q}, zero at all other primes.

For p in B union {q}, the forbidden t residues are -b L^(-1)+a_p^(-1)j for 0<=j<=k. Consequently the nonzero local Fourier coefficient of the hit indicator (or its complement) has magnitude

    sin(pi K/p^2)/(p^2 sin(pi/p^2)) >= 2K/(pi p^2).

For p in B this is >=1/(6pi) (p^2<=12K), and at q it is >=1/(32pi K) (q<8K). The product of the core means outside B is >=e^(-2) because the forbidden densities there are 2/p^2 at odd primes. Thus the core factor at the corresponding B-component frequency has magnitude >=e^(-2)(6pi)^(-n).

The tail-centered observable h-beta has at the q-component character a coefficient whose magnitude is:

- for incidences, |hat h_q(a_q)|, since every other summand and the constant are orthogonal to this nontrivial q-character;
- for distinct losses, |hat h_q(a_q)| prod_{r in C, r!=q}(1-g_r), by expanding h_union=1-prod(1-h_r) and taking the CRT product.

The extra factor in the second case is at least 1-sum_{r>w} K/r^2 >=3/4. The core and tail coordinates are independent under uniform CRT sampling, so F=f(h-beta) has zero mean. Its coefficient at frequency 1/Q* satisfies

    |hat F(1/Q*)| >= 3 e^(-2) (6pi)^(-n)/(128 pi K).

This is an aggregate resonance, not an error in a single conditional count; subtracting beta times the actual core count cancels all frequencies with trivial tail component but not this one.

Now E_N(u)=sum_{j=1}^N F(u+j), a real zero-mean periodic function. Its Fourier coefficient at 1/Q* is hat F(1/Q*) times the geometric window sum, of magnitude >=2N/pi when N<=Q*/2. For any real zero-mean function G on a finite group, max G and max(-G) are each >=|hat G(chi)|/2, since the expectation of the absolute value equals twice the expectation of either signed part. Hence both extrema have magnitude at least c N (6pi)^(-n)/K with the stated c. Periodicity permits translating either phase to lie above M. Finally log Q*=Theta(sqrt(k)) and n=Theta(sqrt(k)/log k) by the prime number theorem, giving both asserted scales. QED.

## What it does and does not tell us

A pure additive error even for distinct near-tail losses, centered by the actual core count, cannot hold uniformly in seed, phase, and window length. The resonance comes from a single tail prime and therefore survives aggregate counting. A fixed multiplicative slack is not ruled out; the certified lower bound divided by N times the core density is exponentially small in n. Neither does this proof give an upper bound on M of the seed, nor an interval starting at M; it does not disprove the target next-term theorem, and does not improve W or R. The previous positive tail-transfer lemma remains valid.

A viable sufficient input for a new no-W sieve is a core count S >= a H exp(-C n) and a one-sided near-tail estimate T_union <= S/2+exp(C' n) for w<r<=Y, with the far tail handled by raw counting and divisor switching (W=4, choose Y large enough relative to the actual guaranteed density). No exact-main-term requirement is needed. The present proof says the slack in that input is substantive, not cosmetic.

For context, Konyagin (2004), *Problems on the set of squarefree numbers*, §4, Lemmas 5–7, uses quadratic Brun sieve estimates and applies the sieve again inside tail-prime classes; DOI https://doi.org/10.1070/IM2004v068n03ABEH000486. This note does not claim to supersede those results.

No new finite numerical witness is needed for this asymptotic argument. The two earlier replays were independently run in the current runtime: the exact moment certificate returned r=30/11 and upper zero-mass ratio 41/11; the switching sanity check returned 636 passing cases. These are checks of those prior lemmas, not of the present asymptotic theorem.
