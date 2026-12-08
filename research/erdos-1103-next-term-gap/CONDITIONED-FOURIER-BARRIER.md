# Conditioned Fourier barrier for a uniform absolute sieve error

**Status: written proof, not Lean-checked or externally reviewed.** No solution of #1103, no priority claim, no upstream PR. This is a negative result about an analytic intermediate estimate, not about the next-term gap conjecture.

Inputs: [quantitative saturation](https://github.com/Svyable/formal-conjectures/blob/472592c77ba55a4e2c2043690605c3556be58826/research/erdos-1103/QUANTITATIVE-SATURATION.md), [referee audit, especially §2](https://github.com/Svyable/unsolved-math-lab/blob/b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857/research/erdos-1103-next-term-gap/REFEREE-GAP.md), and Theorem G in NEXT-TERM-GAP.md. We use the ordinary legal-extension sieve, not the extra saturation update.

## Proposition (actual discrepancy, also in a forbidden tail class)

Let k >= 16, K=k+1, z=ceil(sqrt(2K)), w=4K. Let B be the primes z<p<=2z, n=|B|, Q=prod_{p in B} p^2; assume B nonempty. Let P be either the odd primes <=w or the primes z<p<=w. Fix any prime q>w. In the first case take L=4q^2; in the second take W=4 prod_{3<=p<=z} p^2 and L=Wq^2. More generally the construction works for any L divisible by 4q^2 and coprime to every p in P, provided no additional condition on the seed is imposed by L. Pick b congruent to 1 mod 4 and 0 mod q^2; in the second case also take b congruent to 1 mod W.

There exists a genuine size-k positive seed A, all pair sums including diagonals squarefree, with A congruent to 1 mod 4, and in the second case A congruent to 1 mod W. Write F_p={0} union (-A mod p^2), and alpha=prod_{p in P}(1-|F_p|/p^2). For each integer 1<=N<=floor(Q/2), define the count C_N(u) of x in (b+Lu,b+L(u+N)] with x congruent to b mod L and x mod p^2 outside F_p for every p in P. Then there exist integer phases u_+,u_- with b+Lu_+, b+Lu_- >= max A, such that

    C_N(u_+) - N alpha >= (e^(-2)/pi) N (6pi)^(-n),
    N alpha - C_N(u_-) >= (e^(-2)/pi) N (6pi)^(-n).

In particular, for N=floor(Q/2) both discrepancies are exp(Omega(sqrt(k))) as k tends to infinity. Here n=Theta(sqrt(k)/log k) and log Q=Theta(sqrt(k)), by the prime number theorem. No uniform absolute error exp(O(sqrt(k)/log(k+2))) about the exact product main term can hold for these counts, even just for the upper direction used in the tail-prime step. The progression is a genuinely forbidden tail class since q^2 divides every x in it.

## Proof

1. For p in B put m_p=p^2, h_p=(Q/m_p)^(-1) mod m_p. Prescribe the seed image

       R_p={-L h_p^(-1) j mod m_p : 1<=j<=k}.

   These are k distinct nonzero residues, with no opposite pair: L and h_p are units, and 2k<m_p. At every other odd prime <=w and at q prescribe R_p={1}. Prescribe the common class 1 mod 4. The finite-profile realization lemma in REFEREE-GAP.md §2 yields a genuine seed A with exactly these images. In the W case, every seed element is 1 mod W, and b is a legal small-prime class. There is no bound on M=max A claimed or needed. All prescribed local data are chosen before realizing A.

2. Put T=prod_{p in P} p^2, and define the T-periodic function

       f(t)=prod_{p in P} f_p(t mod p^2),
       f_p(v)=1_{b+Lv mod p^2 not in F_p}.

   Its mean is alpha by CRT. The character exp(2pi i t/Q) on Z/TZ factors as prod_{p in B} exp(2pi i h_p t/p^2), since CRT on Q gives t/Q congruent to sum h_p t/p^2 mod 1. With normalized Fourier coefficients and negative exponential in the transform,

       hat f(1/Q)=prod_{p in B} hat f_p(h_p)
                   * prod_{p in P outside B}(1-2/p^2).

   For p in B the forbidden values of v are -b L^(-1)+h_p^(-1)j mod p^2 for 0<=j<=k. The nontrivial Fourier coefficient of the allowed indicator is minus the coefficient of this forbidden indicator. The shift contributes a unit phase, so

       |hat f_p(h_p)| = |sum_{j=0}^k exp(-2pi i j/p^2)| / p^2
                      = sin(pi K/p^2)/(p^2 sin(pi/p^2))
                      >= 2K/(pi p^2) >= 1/(6pi).

   Indeed p^2>2K, p^2<=4z^2<=12K for K>=17, sin(pi v)>=2v for 0<=v<=1/2, and sin v<=v. The other factors have product at least e^(-2), since log(1-2/p^2)>=-4/p^2 and sum_{j>=3} j^(-2)<=1/2. Thus |hat f(1/Q)| >= e^(-2)(6pi)^(-n).

3. The exact progression count is C_N(u)=sum_{j=1}^N f(u+j), not an approximation with a CRT rounding term. Its centered discrepancy D_N(u)=C_N(u)-N alpha has zero mean on Z/TZ. Its coefficient at 1/Q is hat f(1/Q) times sum_{j=1}^N exp(2pi i j/Q). For 1<=N<=Q/2 the latter has magnitude sin(pi N/Q)/sin(pi/Q)>=2N/pi. Consequently

       |hat D_N(1/Q)| >= (2 e^(-2)/pi) N (6pi)^(-n).

   For any real zero-mean function D, the mean |D| is twice the mean of its positive part and twice the mean of its negative part. Since |hat D|<=mean |D|, both max D and max(-D) are at least |hat D|/2. This proves the two inequalities. Each extremal phase can be translated by any multiple of T; in particular its window start can be made >=M. The physical window length is H=L N, so its exact product main term is (H/L)alpha. No approximation to the progression length is needed.

4. The prime number theorem gives n ~ z/log z and log Q ~ 2z, so log(Q(6pi)^(-n))=2z+o(z). This proves the claimed exponential obstruction. More explicitly, for any fixed C>0, even N=ceil(exp((C+log(6pi)+2)n)) is eventually <=Q/2 and forces both signed discrepancies to exceed exp(Cn) for large k. Thus the obstruction is not restricted to intervals of a full CRT-period scale (in the W case the physical H still contains W). In the no-W case one may choose q between w and 2w by Bertrand's postulate, so log L=O(log k); those physical windows too are on the target exponential k-scale.

## Exact scope and implication

This refutes a proposed *pure absolute* discrepancy estimate |C_N - N alpha| <= exp(O(n)), with an absolute constant uniform over seeds, window starts, lengths, and tail classes. It also refutes the one-sided upper version with the exact main term. It applies both after retaining the old fixed W and after removing it and sieving all small primes.

It does NOT refute an upper bound C_N <= (1+epsilon) N alpha + exp(O(n)) for fixed epsilon>0, or its lower counterpart. The explicit certified lower bound divided by N alpha is small: alpha>=e^(-2)2^(-n), so this certificate relative to the main term is at most (1/pi)(3pi)^(-n). Nor is a window anchored at M produced; the phase argument only gives a window starting at some X>=M with no useful bound on X. This is sufficient to falsify the translation-uniform absolute counting input but says nothing adverse about a gap bound involving M^theta or X^theta. The realization lemma places no controlled bound on M. The original Bonferroni bounds have multiplicative slack already, and this proposition does not rule out sharpening those inequalities with that slack intact.

The load-bearing analytic lesson: do not seek a uniformly tiny absolute remainder by cancellation of CRT rounding errors around the exact Euler-product mean. A viable replacement must exploit relative slack, use a length-dependent error or a tail-class aggregate, or use other information not captured by this pure discrepancy bound. The resonance is introduced by deliberately selecting admissible local images to align a low frequency in the conditioned progression coordinate. Conditioning is not an innocuous extra restriction for an absolute-error argument.

No numerical search or finite computational witness is used. The proposition is an asymptotic construction with an explicit Fourier lower bound and the pinned finite-profile realization lemma as its only seed-realization dependency. The prime number theorem and Bertrand's postulate are standard external inputs. No claim about priority or about improved growth is made.
