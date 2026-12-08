# A modulus-cutoff and conditional-marginal barrier for Erdős #1103

**Status:** written proof of an information/pointwise-sieve barrier, not Lean-checked, externally refereed, or a solution of #1103. The replay below checks a finite probability model, not a seed or interval counterexample. No priority claim.

Inputs: [quantitative saturation](https://github.com/Svyable/formal-conjectures/blob/472592c77ba55a4e2c2043690605c3556be58826/research/erdos-1103/QUANTITATIVE-SATURATION.md), [referee audit](https://github.com/Svyable/unsolved-math-lab/blob/b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857/research/erdos-1103-next-term-gap/REFEREE-GAP.md), and [Theorem G](NEXT-TERM-GAP.md). Both pinned inputs were accessible. The audit already proves a lower bound on the absolute rounding budget; here even **exact** low-modulus marginals are insufficient.

## 1. Exact finite probability lemma

Let n >= 1, 0 <= d < n be integers, 0 < t < 1, and set L = n t / ((d+1)(1-t)). Assume L >= 1. For i=1,...,n let t <= g_i < 1. Let mu be the law of independent Bernoulli(g_i) variables, with 1 meaning forbidden. Put P = product_i(1-g_i).

There are probability laws nu_minus and nu_plus on {0,1}^n with:

* Every marginal on at most d coordinates equals the corresponding marginal of mu (all patterns, not merely all-ones).
* nu_minus(all zero)=0; nu_plus(all zero)=(1+L)P.
* Pointwise nu_minus <= 2 mu and nu_plus <= (1+L) mu.

Proof. First take all g_i=t. Write w_j=binom(n,j)t^j(1-t)^(n-j), the binomial law of the number of ones. Put v_j=w_0(-1)^j binom(d+1,j) for 0<=j<=d+1 and v_j=0 otherwise. The (d+1)-st finite difference of any polynomial of degree <=d is zero, so sum_j v_j h(j)=0 for every such polynomial h. Moreover for 1<=j<=d+1,

    w_j / (w_0 binom(d+1,j))
      = [binom(n,j)/binom(d+1,j)] [t/(1-t)]^j
      >= L^j.

The inequality follows by bounding each (n-i)/(d+1-i) below by n/(d+1). Thus w-v and w+L v are nonnegative and normalized. The first is bounded by 2w (odd j use L>=1); the second is bounded by (1+L)w (even j use L>=1, including j=0). Their masses at zero are 0 and (1+L)w_0. Given j, choose a uniform j-subset of the n positions as the ones. For any specified r<=d positions the probability they are all ones is E[binom(j,r)]/binom(n,r), identical for all three laws. Inclusion-exclusion recovers every pattern on <=d positions.

For heterogeneous g_i, independently flip each zero to one with probability (g_i-t)/(1-t). This coordinatewise Markov kernel maps the reference law to mu and preserves equality of <=d marginals and pointwise domination. The all-zero mass of each law is multiplied by product_i (1-g_i)/(1-t). This proves all assertions. QED.

Full residue version: for finite residue sets F_i modulo pairwise coprime prime squares p_i^2 with |F_i|/p_i^2=g_i, sample a uniform residue within F_i when bit i is 1 and within its complement otherwise, independently conditional on the bits. Then every <=d-coordinate *residue* marginal is exactly uniform, not just its forbidden-event marginal. Domination and the survivor ratios persist. By CRT these are laws on a finite residue ring. Extra prime-square coordinates can be appended independently and uniformly, without changing the survivor ratios for the enlarged sieve (provided its density is positive). A fixed small-prime CRT class can equally be appended as a constant.

## 2. Conditioning on a larger prime square, even with the full unconditional law known

Let mu now denote the reference full residue law of the sieved primes (product uniform, or with a fixed compatible CRT class), and let Pi be its positive survivor probability. Apply section 1 to the block and keep other coordinates as above, obtaining nu_minus and nu_plus on this full space. Let q be another prime and B a nonempty proper subset of residues modulo q^2; beta=|B|/q^2. If beta(1+L)<=1, construct two different joint probability laws, one for each sign:

* q-coordinate uniform;
* conditional on any individual q-residue in B, use nu_sign;
* conditional on any individual q-residue outside B, use rho_sign=(mu-beta nu_sign)/(1-beta).

Nonnegativity follows from domination (2<=1+L), and rho_sign is normalized. The unconditional law of the full old residue vector is exactly mu, since beta nu_sign+(1-beta)rho_sign=mu. Every conditional marginal involving at most d block primes and ANY selection of the other old prime coordinates is the exact reference marginal, since this holds for both mu and nu_sign, hence also rho_sign.

Nevertheless for each c in B,

    Pr_minus(survives | q-residue=c)=0,
    Pr_plus(survives | q-residue=c)=(1+L)Pi.

The unconditional survivor probability is Pi in both models. For the entire set B the joint survivor-and-B probabilities are respectively 0 and beta(1+L)Pi. Thus even exact unconditional survivor density, exact q marginal, and exact conditional low-order residue marginals do not justify a uniform positive conditional lower bound or constant-factor conditional upper bound when L grows. This also applies when B is the actual forbidden set at q, subject to the displayed beta condition. QED.

## 3. Application to genuine seed profiles and a CRT modulus budget

Use the ordinary legal-extension sieve of Theorem G, K=k+1, z=ceil(sqrt(2K)), w=4K. For sufficiently large k take the block of primes 2 sqrt(K)<p<=4 sqrt(K), contained in (z,w]. The referee audit section 2 realizes any finite compatible seed profile, so choose r_p(A)=k for every block prime, e.g. T_p={1,...,k} modulo p^2. These have no zero or opposite pair. Then f_p=K, g_p=K/p^2 >=1/16 and <1/4. The same block works for the stricter saturation sieve: f_p=2k+1, hence 1/16<=g_p<1/2. No restriction on max A is asserted by that realization. Other local profiles may be taken from the realized seed. By the prime number theorem n=number of block primes=Theta(sqrt(k)/log(k)).

Define Q as a budget on the actual CRT modulus contributed by selected prime squares (not the squarefree root, and not the earlier D=W/Pi). For a set of primes with product of their squares <=Q, there are at most d=floor(log Q/log(4K)) block primes. For any fixed C>0, Q=exp(C sqrt(k)/log(k+2)) implies d=O(sqrt(k)/log^2(k))=o(n). Thus for t=1/16, L=n/(15(d+1)) tends to infinity. The exact marginal lemma applies. Counting a fixed W or q^2 inside the budget only decreases the available block degree. In the saturation version use its own w=4(2k+1).

For q>w the forbidden set has beta<=K/q^2 in the legal-extension version, or <=(2k+1)/q^2 in the saturation version. In either case beta(1+L)<=1 for sufficiently large k since n<=k for large k and L<=n/15. Section 2 therefore applies to the whole forbidden set at q, not just a cherry-picked class.

Consequences:
1. Even given all exact residue marginals supported on moduli <=Q, there exists a nonnegative law with zero survivors and those marginals. In particular any pointwise lower sieve weight which is a linear combination of functions supported on such moduli and is bounded above by the survivor indicator has nonpositive expectation under the independent reference law. Indeed it has the same expectation under nu_minus, where the indicator is zero. This includes arbitrary signed coefficients and non-symmetric residue weights, not just odd Bonferroni.
2. A positive main term certified solely by such pointwise lower weights must escape this obstruction, which requires d+1>n/15; hence log Q=Omega(n log k)=Omega(sqrt(k)). This is a necessary modulus scale for that proof architecture, not a lower bound on actual rounding errors.
3. Even supplying the exact unconditional full small/medium-prime law does not imply the needed conditional estimate: the two models of section 2 agree on that law and every retained conditional marginal but have conditional survivor ratios 0 and 1+L. At the target budget the latter is unbounded (for fixed C, at least order log k). In particular the usual upper bound (constant times Pi H/q^2, ignoring a negligible relative error) cannot be derived solely from that information. This does not prove the sum of true tail losses is large.

The models are probability distributions on CRT residue patterns, **not** distributions proved to arise from any contiguous interval of integers or from an actual seed maximum. The seed realization is used only to establish that the local event probabilities in this obstruction are genuine. Neither the maximum M of the realized seed nor the M^theta term is controlled. Consequently this is not a counterexample to Lemma S, to a small-prime maximum-gap bound, or to a sieve using arithmetic structure beyond low-order marginals. A method that uses long moduli with cancellation, or uses a genuinely interval-specific constraint, or exploits M to amortize high-order information, is not ruled out. It is not enough to just retune the modulus cutoff and assume exact or better rounding on retained terms.

## 4. Exact replay (illustrative finite probability model)

Run with Python 3 (standard library only). Verified locally. The uniform-subset argument proves full marginal equality from the checked binomial moments. This is not an actual seed/interval witness.

```python
from fractions import Fraction as F
from math import comb

n, d, t = 120, 3, F(1, 16)
L = n*t/((d+1)*(1-t))
w = [F(comb(n,j))*t**j*(1-t)**(n-j) for j in range(n+1)]
v = [w[0]*(-1)**j*comb(d+1,j) if j <= d+1 else F(0)
     for j in range(n+1)]
beta = F(1,121)
for s in [-1,L]:
    u = [a+s*b for a,b in zip(w,v)]
    rest = [(a-beta*b)/(1-beta) for a,b in zip(w,u)]
    assert all(a >= 0 for a in u+rest)
    assert sum(u) == sum(rest) == 1
    for h in range(d+1):
        assert sum(comb(j,h)*u[j] for j in range(n+1)) == sum(
            comb(j,h)*w[j] for j in range(n+1))
        assert sum(comb(j,h)*rest[j] for j in range(n+1)) == sum(
            comb(j,h)*w[j] for j in range(n+1))
    assert all(beta*b+(1-beta)*c == a for a,b,c in zip(w,u,rest))
    print("L=",L,"scale=",s,"conditional survivor ratio=",u[0]/w[0])
```

Output:
```
L= 2 scale= -1 conditional survivor ratio= 0
L= 2 scale= 2 conditional survivor ratio= 3
```

## 5. Next analytic direction (not proved)

The missing ingredient is a constraint that distinguishes actual interval distributions from these exact-marginal impostors, also on x=c mod q^2. Retaining more high-order correlations with signed cancellation is one possibility; merely summing absolute CRT errors reproduces the existing budget. An interval-specific Fourier/discrepancy estimate would need to remain uniform after the substitution x=c+q^2 t, which permutes each local residue set by an invertible affine map. No such estimate is claimed here. The target every-seed gap remains open in this work. Dot's Lean interval-counting work is untouched.
