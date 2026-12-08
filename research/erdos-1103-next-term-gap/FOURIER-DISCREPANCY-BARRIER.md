# Actual Fourier-discrepancy barrier for the #1103 finite sieve

**Status: written analytic proof, self-checked; not Lean-checked, not independently refereed, no solution or priority claim.** Research-only branch. No finite computational witness is asserted.

Inputs: [quantitative saturation proof, pinned](https://github.com/Svyable/formal-conjectures/blob/472592c77ba55a4e2c2043690605c3556be58826/research/erdos-1103/QUANTITATIVE-SATURATION.md), [referee audit, pinned](https://github.com/Svyable/unsolved-math-lab/blob/b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857/research/erdos-1103-next-term-gap/REFEREE-GAP.md), and [Theorem G, pinned](https://github.com/Svyable/unsolved-math-lab/blob/b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857/research/erdos-1103-next-term-gap/NEXT-TERM-GAP.md).

The audit proves that the absolute Bonferroni rounding *budget* can be exp(Theta(sqrt(k))). Here we prove that a related obstacle exists for the **actual** signed finite-sieve discrepancy, even after retaining all small-prime classes and imposing an additional forbidden class at a larger prime square. This is a barrier to uniform additive error around the exact product density, not to relative-error bounds with slack, and not a disproof of Lemma S.

## Proposition (two versions, separate seed families)

For every sufficiently large integer k, set z=ceil(sqrt(2k+2)), w=4(k+1), B={primes z<p<=2z}, and L=prod_{p in B} p^2. Let W=4 prod_{3<=p<=z} p^2, products here and below over primes. Choose either q=4 (all small-prime classes retained, except the mandatory mod-4 class) or q=W (one legal small-prime class). There exists a genuine k-element positive integer seed A with every pair sum, including diagonals, squarefree and all members 1 mod 4.

Let F_p={0} union (-A mod p^2) for odd p. On the progression x=1+qt let f(t) indicate that x passes all prime-square tests up to w (at p=2 the test is automatic). Define Q=prod_{3<=p<=w, p not dividing q} p^2, a period of f, and mu=prod_{3<=p<=w, p not dividing q}(1-|F_p|/p^2), its exact mean. In the q=W version x=1 mod W is legal at all primes <=z.

For **every** prime ell>w with ell<2w, and in fact every residue class c modulo ell^2, take t0 with 1+q t0=c mod ell^2 and f_ell(u)=f(t0+ell^2 u). It has period Q and exact mean mu. Put d=ell^2 and N_d=floor(L/(2d)). Also consider the unconditioned case d=1, f_1=f and N_1=floor(L/2).

For both cases there exist arbitrarily late windows with positive and negative signed discrepancies, each of magnitude at least

    L/(2 sqrt(2) pi d) * exp(-C sqrt(k)/log(k+2))
    >= exp(c0 sqrt(k))

for absolute C,c0>0, where discrepancy means

    sum_{j=1}^{N_d} f_d(v+j) - N_d mu.

In the conditioned case the integer x-window length is exactly q d N_d, and its exact product prediction is (q d N_d)/(q d) * mu. In particular c=0 is an actual forbidden class at ell for the tail-union-bound argument (ell^2 divides 2x). The windows can start at X>=max A. No lower or upper restriction on max A is asserted.

## Proof

### 1. Compatible profiles and realization

For each odd prime p<=w write h_p=(p^2-1)/2. Prescribe T_p={1,...,min(k,h_p)} mod p^2 for p outside B. For p in B put

    a_p = q (L/p^2) mod p^2,
    T_p = {-a_p j mod p^2 : 1<=j<=k}.

Here a_p is a unit; p>z implies p^2>2k+2. Thus T_p contains exactly k distinct nonzero residues and no opposite pair, since j+j' is positive and <=2k<p^2. All the other profiles also have no zero or opposite pair, and cardinality <=k. At p<=z, T_p contains 1. At every middle prime z<p<=w the cardinality is k.

For completeness, these profiles can be realized by a genuine seed, not just by a formal CRT pattern. Arrange k rows of allowed residues surjectively onto each T_p and give every row the mod-4 residue 1. Inductively realize each row above the current maximum. Fix an auxiliary cutoff C1>=w so that (k+1) sum_{p>C1} p^(-2)<1/2. At the finitely many remaining primes <=C1 choose one legal residue against the already realized rows (a nonzero residue not opposite any preceding residue exists because those residues contain no opposite pair). The specified primes already pass every pair test by construction. CRT gives a progression of fixed modulus D. Among x<=Y above the preceding maximum, failures at primes p>C1 occur only for p<=sqrt(2Y), and at most k+1 bad residue classes per prime. Each class meets the progression in at most Y/(D p^2)+1 points. Thus all tail failures together number at most Y/(2D)+(k+1)sqrt(2Y), whereas the progression supplies Y/D+O(1) candidates. For sufficiently large Y there is a legal choice. Repeat k times. This proves realization, including diagonals, and imposes no useful bound on max A.

### 2. An actual low-frequency Fourier coefficient

Use e(s)=exp(2 pi i s). For a Q-periodic function g and rational alpha with Q alpha integral define hat g(alpha)=Q^(-1) sum_{t mod Q} g(t)e(-alpha t). Since L divides Q, alpha=1/L is such a frequency.

CRT factorization at frequency 1/L: the character is trivial on primes outside B, and its local factor at p in B is e(-b_p t/p^2), with b_p inverse to L/p^2 mod p^2. At a prime in B the forbidden x-residues are precisely {a_p j:0<=j<=k}, so the forbidden t-residues are

    (L/p^2) j - q^(-1) mod p^2,  0<=j<=k.

The sum of a nontrivial character over all p^2 residues is zero, so the allowed local Fourier coefficient is the negative of the forbidden one. Translation affects phase only. The exact magnitude is

    |hat f(1/L)| =
      prod_{p in B} [sin(pi(k+1)/p^2)/(p^2 sin(pi/p^2))]
      * prod_{3<=p<=w, p not dividing q, p not in B} (1-|F_p|/p^2).

This is an actual coefficient, not an upper-bound budget from triangle inequalities. For q=W, replacing 1 by any other legal small-prime CRT representative changes phases only and the proof remains valid.

For p in B, (k+1)/p^2 is between 1/18 and 1/2 (z<=1.5 sqrt(2k+2) for k>=1). The sine inequality sin(pi u)>=2u on [0,1/2] and sin(pi/p^2)<=pi/p^2 give each local magnitude >=1/(9 pi). The number of small primes and of primes in B is O(sqrt(k)/log(k+2)). All small-prime allowed densities are >=4/9 by the no-opposite-pair property. For p>z each forbidden density is (k+1)/p^2<1/2, and

    sum_{p>z} (k+1)/p^2 = O(sqrt(k)/log(k+2))

by the standard prime-counting bound and partial summation. Since log(1-u)>=-2u for u<=1/2, the outside-band product is >=exp(-O(sqrt(k)/log(k+2))). Hence

    |hat f(1/L)| >= exp(-C sqrt(k)/log(k+2)).

The prime number theorem gives log L = 2(theta(2z)-theta(z)) ~ 2z, in particular Theta(sqrt(k)). No other non-elementary input is needed.

### 3. Conditioning: exact frequency transport, no equidistribution assumption

Let d=ell^2 with w<ell<2w. Since gcd(q,ell)=1, t0 exists for each c. Since gcd(d,Q)=1, the map u -> t0+d u permutes residues mod Q. It follows that f_d(u)=f(t0+d u) has the same mean mu and, by changing variables in the Fourier sum,

    hat f_d(d/L) = e(t0/L) hat f(1/L).

For d=1 take t0=0. The magnitude is identical in both cases. The frequency d/L is still small because d=O(k^2) and L=exp(Theta(sqrt(k))). This explicitly tracks the loss after imposing the larger prime square; it is only the polynomial factor d in the next step. Bertrand's postulate guarantees at least one ell in the stipulated range.

### 4. Moving-window discrepancy of both signs

Define the Q-periodic, mean-zero function

    D_d(v) = sum_{j=1}^{N_d} f_d(v+j) - N_d mu.

Its Fourier coefficient at alpha=d/L is hat f_d(alpha) times sum_{j=1}^{N_d} e(alpha j). For sufficiently large k, 0<alpha<=1/4, and 1/4<=N_d alpha<=1/2. The geometric sum therefore has magnitude at least

    sin(pi N_d alpha)/sin(pi alpha) >= L/(sqrt(2) pi d).

For any real periodic mean-zero function D, its normalized mean absolute value equals twice the mean positive part and twice the mean negative part. Every Fourier coefficient in magnitude is at most the mean absolute value, so max D and -min D are both >= half the magnitude of each coefficient. Applying this to D_d yields the asserted lower bound on both signs. Since log L=Theta(sqrt(k)), log d=O(log k), and the loss in the Fourier coefficient is O(sqrt(k)/log(k+2)), the bound is exp(Omega(sqrt(k))). Periodic repetition puts either witness window beyond any fixed max A. QED.

## What is and is not ruled out

The proposed uniform additive replacement

    |S_c(X,H) - (H/(q ell^2)) mu| <= exp(O(sqrt(k)/log(k+2)))

for all X>=max A and H, all genuine k-seeds, and forbidden c at ell>w, is false. Even its upper-only version with the exact mean fails. Here S_c is the finite-sieve survivor count in (X,X+H] inside x=1 mod q, x=c mod ell^2. For q=4 the CRT loss has already been removed; for q=W the obstruction lies in the same middle-prime sieve as Theorem G. This strengthens the audit's budget-only obstruction. It does not contradict the existing Bonferroni bounds.

**Important limitations:** The witness window has progression length N_d approximately L/(2d), exponentially larger than the hoped-for intrinsic scale. Its endpoints can be far beyond M, and realization does not bound M in k. The lower bound for discrepancy does not show a fixed fractional deviation from N_d mu. Indeed the displayed lower bound is only of order N_d exp(-O(sqrt(k)/log k)), and the selected harmonic's magnitude relative to mu is exponentially small in |B|: each band factor divided by its local allowed density is at most 0.7 for large k, by sin(pi g)<=1 and 1-g>=1/2 with p^2 sin(pi/p^2) tending to pi. Thus this argument does NOT refute a bound of the form S_c <= (1+epsilon) H mu/(q ell^2)+E(k), for fixed positive epsilon, or its matching lower counterpart. It does not produce a long gap, a counterexample to the desired M^theta gap, or a barrier to using seed height in a genuinely controlled way. It only rules out uniform absolute additive approximation about the exact density.

**Next analytic target:** retain multiplicative slack (e.g. lower count >=c1 H mu/q-E(k), conditional upper count <=c2 H mu/(q ell^2)+E(k) for absolute c1,c2>0 with sufficient tail slack), or control the sum of tail-class counts directly rather than demanding uniform tiny signed discrepancy in each class. A maximum-gap estimate for the small-prime pattern alone supplies neither. This note does not prove those inputs.

No computation was used. The seed existence and the arbitrarily late witness windows are quantified analytically; no finite numeric seed or window is claimed. No upstream PR, formalization, or solution claim.
