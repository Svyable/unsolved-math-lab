# Tail localization and divisor switching: decoupling the height term

**Status: written analytic proof, self-checked; not Lean-checked or independently refereed. No solution or priority claim.** This note improves the every-seed bound in [Theorem G](NEXT-TERM-GAP.md), and is compatible with the limitation in [FOURIER-DISCREPANCY-BARRIER.md](FOURIER-DISCREPANCY-BARRIER.md). It concerns ordinary legal extensions, not the stronger simultaneous local saturation update. No computation is used.

## Main result

For an absolute constant C, every nonempty k-element positive integer seed A with all pair sums (including diagonals) squarefree, M=max A, and integer X>=M has a legal candidate in an integer window (X,X+H] with

    H <= exp(C sqrt(k)) + exp(C sqrt(k)/log(k+2)) X^(1/3).

More precisely the window can be chosen to contain > H mu/16 candidates, where mu is the odd-prime product density through w=4(k+1), as defined below.

The first summand still has the old intrinsic exponential order. The coefficient of the height term has the target order. This is not Lemma S. The new features are eliminating the fixed small-prime CRT modulus for ordinary extensions, localizing the conditional error sum to a density-dependent cutoff, making the rounding budget linear, and replacing the square-root height cost by a cube-root cost. The cutoff has no dependence on X or H.

## 1. Abstract tail-transfer lemma

Let F=k+1, w=4F. Let q be a positive multiple of 4 all of whose prime factors are <=w, and b mod q a class whose mod-4 residue equals the common residue of the seed. Let S(X,H) count x in (X,X+H], x=b mod q, passing all odd prime-square legality tests p<=w. Let S_(ell,c)(X,H) also require x=c mod ell^2. Assume 0<mu<=1 and E>=1 such that, for all integer X>=M and H>=1,

    S(X,H) >= (7/8) H mu/q - E,
    S_(ell,c)(X,H) <= (9/8) H mu/(q ell^2) + E

for primes w<ell<=Y=ceil(16F/mu) and every forbidden c at ell. No bound is assumed for ell>Y. Set D=q/mu. Then the legal count N(X,H) satisfies

    N(X,H) >= (15/32) H/D - E(1+FY) - 48 F^2 D
              - 3 F (X+H)^(1/3).

In particular with B0=E(1+FY)+48F^2D, choose the integer

    H=ceil(16 D B0 + 48 F D X^(1/3) + (48 F D)^(3/2)).

Then N(X,H)>=9H/(32D)>H/(4D). In big-O form,

    H = O(D E (1+F^2/mu) + F^2 D^2 + F D X^(1/3)).

All constants are absolute. The (FD)^(3/2) term is absorbed by F^2D^2 since FD>=1. The statement uses no unproved regularity of the finite sieve.

### Proof

Every odd prime failure for x is witnessed by p^2 dividing x+a for some a in A union {0}. The a=0 case accounts for the diagonal, since p is odd. There are F shifts. The mod-4 class already guarantees all new sums are nonzero mod 4. Let U=X+H and set Z=max(48 F D,U^(1/3)); then Z>=Y because Y<=17F/mu and q>=1.

Split tail primes into three ranges.

**I. w<p<=Y.** Use the assumed conditional upper bound on each of at most F forbidden classes. The sum of reciprocal squares over integers n>w is <=1/w, so the total lost is <=

    (9/32) H/D + FY E.

**II. Y<p<=Z.** Drop every finite-sieve restriction except x=b mod q. CRT with p^2 gives at most H/(q p^2)+1 points per forbidden class. The total lost is <=

    F H/(q Y) + F Z <= H/(16D) + F Z.

This counts some non-survivors too, which is harmless for an upper bound.

**III. p>Z.** Drop all finite-sieve restrictions, even the progression, and switch divisors. For each fixed shift a in A union {0}, write x+a=m p^2. All x in the window satisfy X+a<x+a<=U+a<=2U, so m<=2U/Z^2. For each positive integer m in that range, the real interval for p has length

    sqrt((U+a)/m)-sqrt((X+a)/m)
    = H/[sqrt(m)(sqrt(U+a)+sqrt(X+a))]
    <= H/sqrt(m U).

Count all integers in that interval, not only primes, at cost at most H/sqrt(m U)+1. The elementary sum over m<=T of m^(-1/2) is <=2 sqrt(T), including T<1 where the sum is empty. Thus for each shift the number of pairs, and hence of offending x, is <=

    2 sqrt(2) H/Z + 2U/Z^2.

For all F shifts, the total is <= H/(16D)+2F U^(1/3), by Z>=48FD and Z>=U^(1/3). There is no appeal to distribution of large primes or to conditional small-prime counts here.

Subtract all three tail upper bounds from the assumed lower bound. The main coefficient is 7/8-9/32-1/16-1/16=15/32. Since Z<=48FD+U^(1/3), the displayed N bound follows. Finally U^(1/3)<=X^(1/3)+H^(1/3). Each of B0, 3F X^(1/3), 3F H^(1/3) is <=H/(16D) for the chosen H. Therefore N>=9H/(32D)>H/(4D). QED.

## 2. Unconditional application: remove W entirely for ordinary legality

All seed members are odd because their diagonals are squarefree; no two can differ mod 4 because their sum would be divisible by 4. Take q=4, b their common mod-4 class. For each odd prime p<=w use F_p={0} union (-A mod p^2), f_p=|F_p|, g_p=f_p/p^2. The seed image contains no zero or opposite pair, hence

    f_p<=min(F,(p^2+1)/2),   0<=g_p<=5/9.

This upper bound is the reason we can include **all** odd primes <=w in the Bonferroni stage, rather than fixing one class for each p<=z. It need not hold for the stronger saturation-update sieve.

Define

    mu=prod_{3<=p<=w}(1-g_p),
    lambda=sum_{3<=p<=w} g_p,
    Phi=sum_{3<=p<=w} f_p,
    m=least odd positive integer >= e^2 lambda+3,
    R=sum_{j=0}^{m+1} Phi^j/j!.

For every subset of tested primes, the intersection interval count in the progression b mod 4 differs from (H/4) times the product of its g_p by at most the product of its f_p. This is exactly the CRT interval lemma from Theorem G. Upon imposing x=c mod ell^2, ell>w, the identical error bound holds with H/4 replaced by H/(4 ell^2). The same R therefore applies on conditioning; no new modulus factor enters R.

For clarity, the product/truncation comparison extends to the slightly larger g_p range: -log(1-g_p)<=g_p/(1-g_p)<=3g_p, so mu>=exp(-3 lambda). For j=m+1,m+2, the elementary symmetric sum e_j(g)<=lambda^j/j!<=(e lambda/j)^j<=exp(-j)<=mu/8 (with the zero-lambda case immediate). Ordinary odd/even Bonferroni then gives the exact hypotheses of the transfer lemma with E=R, q=4.

Put z=ceil(sqrt(2F)). Using the standard prime-counting upper estimate and partial summation,

    lambda <= (5/9) pi(z) + F sum_{p>z} p^(-2)
           = O(sqrt(k)/log(k+2)).
    log(1/mu)<=3 lambda=O(sqrt(k)/log(k+2)).
    Phi<=F w=4F^2.
    m=O(1+sqrt(k)/log(k+2)), log R=O(sqrt(k)).

The transfer lemma now yields

    H=O(F^2 R/mu^2 + F X^(1/3)/mu + 1),

with absolute constants. In particular

    H <= exp(C sqrt(k)) + exp(C sqrt(k)/log(k+2)) X^(1/3)

after enlarging C, including bounded k. The legal count exceeds H/(4D)=H mu/16. No fixed CRT cost is hidden in the height coefficient. No additional cutoff depending on H or X is hidden in the rounding term. The number Y of possible conditional primes is at most exp(O(sqrt(k)/log(k+2))), counting even all integers. This completes the main result.

## 3. Comparison and remaining weakness

* The original proof in Theorem G has intrinsic term O((F R D)^2) and height term O(F D sqrt(X)), with D=W/Pi and R for middle primes only.
* Applying section 1 **without changing the middle sieve or fixed W** gives intrinsic term O(D R(1+F^2/Pi)+F^2 D^2) and height term O(F D X^(1/3)). This comparison holds with the SAME original R, W and Pi. In particular the dependence on R is linear, and the extra coefficient on that term beyond D and R is exp(O(sqrt(k)/log(k+2))). It is not a claim that the order of log R improved.
* Applying section 2 drops W, but changes the Bonferroni budget to one for all odd primes <=w. Its exponential order remains exp(O(sqrt(k))), potentially with a different constant. We do not count this as an independent improvement in the intrinsic exponent. The smaller height coefficient is genuine because the enlarged R appears only in the height-independent term.
* If the finite sieve can satisfy the two relative-slack bounds in section 1 with q=4, mu>=exp(-O(sqrt(k)/log(k+2))) and E<=exp(O(sqrt(k)/log(k+2))), this lemma proves the requested target with theta=1/3. Conditional estimates are needed only for w<p<=Y, not for all p up to a height-dependent limit. Even there one could replace individual upper estimates by an aggregate upper bound (9/32)H/D+FY E, since this is their only use.
* The Fourier barrier remains intact: we use multiplicative slack and never assert tiny signed discrepancy about the exact mean. The divisor switching is an unconditional counting argument for the large-prime tail and is not a claimed replacement for the finite-sieve Bonferroni budget.
* For any fixed theta>1/3 (theta<1), the main result implies the target on the restricted high-seed regime X=M>=exp(C_theta sqrt(k)) for sufficiently large C_theta. It leaves the uniform small/intermediate-height regime and the intrinsic rounding exponent unresolved. This restriction is not proposed as a way to hide the remaining loss.

No computational witness, heuristic inference, new formalization, upstream PR, or solution claim.
