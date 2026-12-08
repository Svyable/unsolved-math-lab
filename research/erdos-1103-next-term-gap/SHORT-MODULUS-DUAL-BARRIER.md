# Limited-independence obstruction to short-modulus pointwise sieves

**Status: written proof, not Lean-checked or externally reviewed.** The arithmetic replay below checks a finite moment certificate, not the asymptotic theorem or a finite squarefree-sum seed. No upstream PR, no priority claim, no solution of #1103. This extends CONDITIONED-FOURIER-BARRIER.md on this research branch.

## 1. Claim and scope

The previous Fourier barrier rules out a tiny pure absolute discrepancy about the exact product main term, but leaves fixed multiplicative slack open. Here we show that even multiplicative slack cannot rescue the entire class of pointwise modular majorants/minorants built from sufficiently short moduli. This is a barrier for the *method*, not for actual interval counts.

Use the notation of Theorem G in NEXT-TERM-GAP.md: K=k+1, z=ceil(sqrt(2K)), w=4K. Let B={p prime: z<p<=2z}, n=|B|. For k>=16 and n>=11, choose any integer d>=0 with d+1<=n/11. Fix a prime q>w. Let P be either all odd primes <=w, or just z<p<=w. In the first case L=4q^2; in the second L=Wq^2 with W=4 prod_{3<=p<=z}p^2. Choose b congruent to 1 mod 4 (1 mod W in the second case) and 0 mod q^2.

There exists a genuine k-element seed A of positive integers with all pair sums including diagonals squarefree, with A congruent to 1 mod 4 (1 mod W in the second case), such that the following holds. Write F_p={0} union (-A mod p^2), T=prod_{p in P}p^2, and

    f(t)=prod_{p in P} 1_{b+Lt mod p^2 not in F_p},
    alpha=prod_{p in P}(1-|F_p|/p^2)>0.

Let V_d be the real vector space spanned by arbitrary functions of the residues t mod p^2 for subsets J of P with |J intersect B|<=d. No restriction on coefficients, the number of terms, or dependence on primes outside B. For any U,V in V_d satisfying U(t)<=f(t)<=V(t) pointwise for all t (equivalently for all t with b+Lt>M), normalized uniform averages on Z/TZ satisfy

    E_uniform U <= 0,
    E_uniform V >= alpha * (1+n/[11(d+1)]).

Each inequality holds independently if only its corresponding pointwise comparison is assumed. In particular, no positive lower-sieve main term exists in this space, and for d=o(n) no fixed-factor upper-sieve main term exists.

A CRT weight supported on moduli D<=exp(C n) for any fixed C belongs to V_d with d=floor(log D/(2 log z))=o(n), if the moduli are products of the prime squares. The same conclusion with log z in the denominator holds if powers p^1 are allowed. Here D refers to the extra moduli in the progression coordinate, not the already imposed L. By the prime number theorem n=Theta(sqrt(k)/log k). Thus the upper-sieve inflation factor is Omega(log k) for a fixed target-scale cutoff (for sufficiently large k). A pointwise minorant with a positive mean, or a majorant with a fixed factor, requires at least one term depending on Omega(n) block primes, hence a product modulus exp(Omega(sqrt(k))). This is a support-modulus lower bound, NOT a lower bound on the number of terms or their actual rounding error.

## 2. Explicit moment-matching lemma

Let n>=1, 0<rho<1, d>=0, d+1<=n, and r=n rho/((d+1)(1-rho))>=1. Put

    b_j = binom(n,j) rho^j (1-rho)^(n-j)   (0<=j<=n),
    v_j = (-1)^j binom(d+1,j)             (0<=j<=d+1),
    v_j = 0                               (j>d+1).

Define two distributions on weights j by

    b_j^- = b_j - b_0 v_j,
    b_j^+ = b_j + r b_0 v_j.

Both are nonnegative: for 1<=j<=d+1,

    b_j / (b_0 binom(d+1,j))
       = (rho/(1-rho))^j prod_{i=0}^{j-1}(n-i)/(d+1-i)
       >= r^j >= r >= 1.

The minus distribution subtracts at even j (including j=0, where the mass becomes zero); the plus distribution subtracts at odd j. Both sum to one since sum v_j=0. For every polynomial P(j) of degree <=d, sum v_j P(j)=0 by the (d+1)-st finite difference identity. Thus both distributions match the first d moments of Bin(n,rho).

To obtain distributions on {0,1}^n, sample a weight j and then a uniformly random j-element subset of coordinates to mark 1. The probability that any specified s<=d coordinates are all 1 is E[binom(j,s)]/binom(n,s)=rho^s. Inclusion-exclusion gives the full independent Bernoulli(rho) joint law on every subset of at most d coordinates (for d=0 the assertion is vacuous). Nevertheless,

    Pr_minus(all zero)=0,
    Pr_plus(all zero)=(1+r)(1-rho)^n.

Unequal marginals: for prescribed rho<=g_i<1, independently sample Z_i~Bernoulli((g_i-rho)/(1-rho)), and replace X_i by X_i OR Z_i. The new vectors have the independent Bernoulli(g_i) joint law on every subset of at most d coordinates. Their all-zero probabilities are respectively 0 and (1+r)prod_i(1-g_i). This follows because the all-zero event requires both vectors to be identically zero.

## 3. Apply to the actual conditioned sieve

At every p in B prescribe R_p={1,...,k} mod p^2. This consists of distinct nonzero residues with no opposite pair since p^2>2K. At other odd primes <=w and at q prescribe R_p={1}; prescribe 1 mod 4. The finite-profile realizability lemma in REFEREE-GAP.md §2, pinned at b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857, gives a genuine seed with these images. In the W case the fixed small-prime class is legal. The q^2 class is actually forbidden since it divides x and therefore 2x.

At block primes g_p=K/p^2>=1/12 (p^2<=4z^2<=12K for k>=16) and g_p<1/2. In the progression t coordinate the map t -> b+Lt is a bijection mod p^2, so these probabilities are unchanged by conditioning. Set rho=1/12, giving r=n/[11(d+1)]. Apply the lemma to the block hit indicators, then sample residues t mod p^2 conditionally uniformly from the forbidden or allowed set as specified by each hit indicator. At every p outside B sample a uniform residue independently of everything else. CRT identifies these joint residue distributions with two probability measures mu_minus and mu_plus on Z/TZ.

For any J containing at most d block primes, the full joint residue law on J is exactly the same as under uniform CRT sampling. Thus for every G in V_d,

    E_mu_minus G = E_uniform G = E_mu_plus G.

But f has mean 0 under mu_minus and mean (1+r)alpha under mu_plus. Taking expectations in the pointwise comparisons gives the two claimed inequalities. All CRT residue tuples correspond to actual integers in the conditioned q^2 class, and can be translated by T in t to lie above M, so global pointwise validity is equivalent to pointwise validity above M. No claim is made that the dual measures are realized by a single contiguous interval or have a controlled window start. The argument works even without conditioning, or with any additional fixed progression modulus coprime to the block and other sieved primes. In particular it does not rely on the specific forbidden phase at q.

## 4. Interpretation for the next analytic move

- Merely changing Bonferroni to optimized, signed or residue-dependent pointwise sieve weights of short product-modulus support cannot give the desired positive lower main term. This includes trying to preserve a fixed multiplicative slack rather than exact equidistribution.
- The tail-conditioned upper step is also obstructed in the same class: the required upper main-term factor diverges at target-scale modulus cutoff, even though the old proof needs a fixed factor.
- The proof does not say that a long-support weight necessarily has large rounding error. Finding cancellation or a different interval estimate for long-support weights is still possible.
- The obstruction is to globally valid modular majorants/minorants, not to weights which are only valid on the actual finite interval, nor to estimates exploiting actual interval geometry, arithmetic relations between frequencies, or aggregate tail incidence.
- As in the Fourier barrier, finite-profile realizability gives no useful bound on M. Nothing here contradicts the proposed next-term gap involving M^theta.
- No claim about the saturation-update sieve is necessary: the ordinary legal-extension sieve already has this obstruction.

## 5. Exact arithmetic replay (finite dual certificate only)

Run with Python 3, no dependencies. The n=120 example checks normalization, nonnegativity, all binomial moments up to degree 3, and the two all-zero probabilities using rational arithmetic. It is a witness to the moment lemma, not a computed seed and not evidence needed for the proof.

```python
from fractions import Fraction as F
from math import comb

n, d, rho = 120, 3, F(1, 12)
b = [comb(n,j)*rho**j*(1-rho)**(n-j) for j in range(n+1)]
r = F(n,d+1)*rho/(1-rho)
minus, plus = b.copy(), b.copy()
for j in range(d+2):
    delta = b[0]*(-1)**j*comb(d+1,j)
    minus[j] -= delta
    plus[j] += r*delta
for a in (minus, plus):
    assert min(a) >= 0 and sum(a) == 1
    for s in range(d+1):
        assert sum(a[j]*comb(j,s) for j in range(s,n+1)) == comb(n,s)*rho**s
assert minus[0] == 0 and plus[0]/b[0] == 1+r
print("n,d,rho:", n,d,rho, "r:",r,
      "lower zero mass ratio:",minus[0]/b[0],
      "upper zero mass ratio:",plus[0]/b[0])
```

Executed output:
```
n,d,rho: 120 3 1/12 r: 30/11 lower zero mass ratio: 0 upper zero mass ratio: 41/11
```
