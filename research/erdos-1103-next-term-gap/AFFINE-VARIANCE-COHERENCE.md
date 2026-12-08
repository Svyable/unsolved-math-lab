# Affine-averaged sieve variance and a coherent Fourier-mode obstruction

**Status:** written proof, self-checked; separate exact finite replay executed locally. Not Lean-checked, independently refereed, or a solution/priority claim. Continues [ORTHOGONAL-POLYNOMIAL-SIEVE.md](ORTHOGONAL-POLYNOMIAL-SIEVE.md), [BALANCED-HEAD-DIVISOR-TAIL.md](BALANCED-HEAD-DIVISOR-TAIL.md), and [MODULUS-CUTOFF-BARRIER.md](MODULUS-CUTOFF-BARRIER.md). This attacks the proposed collective squared-discrepancy route. No upstream PR, no changes to Dot's work.

## 1. Exact affine mean-square lemma

Let W>=2 be an integer, G=Z/WZ, and f:G->{0,1} any indicator with mean Pi>0. For integers H>=1, b uniform in G, and r independently uniform among the units of G, define

    C_H(b,r)=sum_{j=1}^H f(b+rj).
    rho(W)=W/phi(W).

Then

    E C_H = H Pi,
    Var(C_H) <= rho(W) H Pi(1-Pi).

The constant is independent of H and of the arrangement of the allowed residues. In particular no factor W or sqrt(W) remains (apart from the mild Euler factor rho).

Proof. Normalize Fourier coefficients by
hat f(a)=W^(-1) sum_{x mod W} f(x) exp(-2 pi i a x/W), and write D_H(u)=sum_{j=1}^H exp(2 pi i j u). Parseval in b gives, for fixed r,

    E_b |C_H-H Pi|^2 = sum_{a != 0 mod W} |hat f(a)|^2 |D_H(ar/W)|^2.

For a!=0 let m=W/gcd(a,W)>1 be its additive order. As r ranges uniformly over units mod W, ar/W mod 1 is uniform among u/m with gcd(u,m)=1. This follows from surjectivity of the reduction of units mod W to units mod m, by CRT on prime powers.

Write H=lm+s with 0<=s<m. For all nonzero u mod m, full periods cancel, so D_H(u/m)=D_s(u/m). Orthogonality over the m frequencies gives

    sum_{u != 0 mod m} |D_H(u/m)|^2 = m s - s^2 <= m H.

Consequently E_r |D_H(ar/W)|^2 <= (m/phi(m)) H <= rho(W) H. Summing the nonzero Fourier energies, whose total is Pi-Pi^2 by Parseval and f^2=f, proves the result. QED.

This is a genuine density-linear mean-square estimate, but only with uniform invertible dilation as well as translation. It is not asserted for consecutive windows of a fixed undilated pattern.

## 2. Conditioning on larger prime squares and simultaneous control

Let f be the exact indicator of all odd-prime tests up to w in an ordinary legal-extension sieve, W=product_{3<=p<=w} p^2, Pi=product(1-g_p). Fix q>w prime and c mod q^2. Restrict j in [1,H] to j=c mod q^2. There are N_{q,c} such indices, with |N_{q,c}-H/q^2|<=1. The conditioned count is

    C_{q,c}(b,r)=sum_{1<=j<=H, j=c mod q^2} f(b+rj).

For fixed r, shift b by r times the first progression index; uniformity of b is preserved. The resulting step is r q^2, uniform among units mod W because gcd(q,W)=1. The lemma applies (a shift of the summation index has no effect):

    E C_{q,c}=N_{q,c} Pi,
    Var(C_{q,c})<=rho(W) N_{q,c} Pi(1-Pi).

This is also true with a fixed common mod-4 candidate class, by using j to index the odd-prime tests along that class; multiplication by 4 permutes units mod W, and imposing a condition on the actual candidate mod q^2 is equivalent to imposing one on j. The formula is valid for N=0 with zero count and variance.

For a finite V>=w, assume H>=2V^2, fix 0<epsilon<1, and use Chebyshev plus union bound. With probability at least

    1 - rho(W)/(epsilon^2 H Pi) * (1+2 V^5),

the unconditioned count and ALL counts C_{q,c}, for every prime w<q<=V and every c mod q^2, are within relative epsilon of their respective means. Indeed N_{q,c}>=H/(2q^2), so each failure probability is at most 2 rho(W)q^2/(epsilon^2 H Pi). Sum over q^2 classes at each q, and bound sum_{q<=V}q^4<=V^5. No independence between the conditioned counts is required. A smaller union bound applies if only the forbidden classes are needed.

For ordinary size-k squarefree-sum seeds, let K=k+1, w=4K, and take V=ceil(96K/Pi) as in the complementary-divisor tail. The earlier uniform density estimate gives log(1/Pi)=O(sqrt(k)/log(k+2)). Also rho(W)=product_{3<=p<=w}(1-1/p)^(-1)<=w, by bounding by the telescoping product over all integers 2..w. Therefore for fixed epsilon and H>=max(2V^2,100 rho(W)(1+2V^5)/(epsilon^2 Pi)), all these estimates hold simultaneously with probability at least 0.99, and this sufficient H is exp(O(sqrt(k)/log(k+2))).

**Scope:** this is a finite-local-sieve result on the affine orbit of a fixed profile, not a theorem about the next legal integer in a fixed seed. Uniform r ranges over units of W, which is huge (log W=Theta(k) for w=4K). It is not a bounded dilation or a short contiguous window of the original seed. The local multiplication r^{-1}F_p preserves the forbidden zero and opposite-pair compatibility, so such transformed profiles are realizable by actual seeds at finitely many primes, by the referee audit; the realization and simultaneous phase selection give no useful bound on their maximum M. In particular the complementary-divisor far tail cannot simply be combined with this probabilistic estimate to claim the target. The full modulus cost is in the averaging domain and is explicitly not controlled at the target scale.

## 3. A coherent mode on genuine seed profiles

Here is why one cannot simply discard the averaging over r, or replace it by short steps and expect the same density-linear variance estimate.

Let K=k+1 and, for sufficiently large k, P={primes p:2 sqrt(K)<p<=4 sqrt(K)}. Set n=|P| and W_B=product_{p in P} p^2. By PNT n=Theta(sqrt(k)/log k) and log W_B=Theta(sqrt(k)); in particular log W_B/n=Theta(log k). These primes lie below w=4K.

For each p in P, put b_p=(W_B/p^2) mod p^2, a unit, and prescribe the seed projection

    T_p={-j b_p mod p^2: 1<=j<=k}.

These k residues are distinct, nonzero, and have no opposite pair, since 2k<p^2. By [the referee realization lemma](https://github.com/Svyable/unsolved-math-lab/blob/b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857/research/erdos-1103-next-term-gap/REFEREE-GAP.md) a genuine size-k squarefree-sum seed has all these projections simultaneously. Its forbidden set at p is precisely F_p={j b_p:0<=j<=k}. Write f_B for the block's exact survivor indicator, Pi_B its density, and normalize Fourier coefficients as in section 1.

The CRT representation x=sum_p x_p (W_B/p^2) b_p^{-1} mod W_B shows that the Fourier coefficient of f_B at frequency 1/W_B factors into local coefficients at frequency b_p^{-1}/p^2. Because the frequency is nonzero locally, the Fourier coefficient of the allowed indicator equals minus that of the forbidden indicator. By the geometric sum identity its absolute value is

    sin(pi K/p^2)/(p^2 sin(pi/p^2))
    >= (2/pi) K/p^2 >= 1/(8 pi) > 1/32.

Here 1/16<=K/p^2<1/4 and sin(pi u)>=2u on 0<=u<=1/2. Thus

    |hat f_B(1)| >= 32^(-n).

One may use just this block, or extend to the full sieve on odd primes <=w of the realizing seed. Let W be its period, a multiple of W_B, f its full indicator and Pi its density. At frequency 1/W_B (index W/W_B modulo W), all complementary local frequencies are zero. Their coefficients are precisely their positive densities, so in either case

    |hat f(W/W_B)| >= Pi 32^(-n).

This uses exact CRT factorization, not an assumption of independence of interval counts. Mod-4 constraints are handled by a factor 4 in the step if desired.

For any positive integer step r and H satisfying Hr<=W_B/2, the Dirichlet sum obeys

    |D_H(r/W_B)| >= (2/pi)H >= H/2.

This follows directly from sin(pi Hr/W_B)>=2Hr/W_B and sin(pi r/W_B)<=pi r/W_B. It does not require r to be a unit for the lower bound. Retaining this single Fourier term in Parseval, for b uniform mod W,

    Var_b C_H(b,r) >= (H^2 Pi^2/4) 32^(-2n).       (COHERENCE)

For a prescribed larger-prime-square progression use sample length N and step r q^2 instead. The same lower bound, with H replaced by N, holds whenever N r q^2<=W_B/2. With the common mod-4 class replace r by 4r. The initial progression residue only shifts b and does not affect the variance. This proves a simultaneous obstruction for every short step in the stated range, not just r=1.

### Consequences and limits

For the full sieve, the earlier uniform density bound implies Pi>=exp(-B n) for some absolute B and sufficiently large k. Fix C>B+2 log 32+1, take H=ceil(exp(C n)), and let 1<=r<=exp(C' n) for any fixed C'. Then Hr<=W_B/2 eventually. The ratio of the lower bound (COHERENCE) to H Pi is at least (1/4)exp((C-B-2 log 32)n), which grows faster than any power of k. The same conclusion holds for samples with a larger-prime-square condition of length N=H and q<=exp(C'' n) coprime to W, since 4Hrq^2<=W_B/2 eventually. For example one can take q>w with q=O(k) by Bertrand's postulate. The underlying physical interval for this conditioned sample has length on the order of H q^2 (or H r q^2 if the dilation is included in the step), still exp(O(n)) for these step bounds.

Thus no uniform bound Var_b C_H<=k^D H Pi with a fixed D can hold for every realizable seed profile at these target-scale sample lengths, even after averaging over any distribution of the indicated short steps. Also, for H=floor(W_B/4) and r=1, the absolute RMS error is exp(Omega(sqrt(k))), so an H-independent additive RMS bound exp(O(sqrt(k)/log k)) over all H is impossible.

**This is not a gap counterexample.** The lower bound is exponentially small relative to (H Pi)^2. It does not rule out an adequate relative-discrepancy estimate, a sharper treatment of low-frequency modes, or a different sieve architecture. Nor does the realization argument bound M or tie a bad phase to the seed maximum. The obstruction is to a density-linear variance bound on translations/short steps, not to the target theorem. It applies to the exact finite survivor indicator, not merely one choice of orthogonal-polynomial certificate.

## 4. Exact finite replay with an actual seed

The following was executed locally with Python 3 and NumPy. All asserted equalities/inequalities are checked with exact integers and Fraction. The small array entries and dot products are far below int64 limits. The replay uses the odd-prime block (not all primes of the actual seed), and includes a q>w conditioned sample.

```python
from math import gcd, isqrt, prod
from fractions import Fraction as Q
import numpy as np

k=3; ps=(5,7); W=prod(p*p for p in ps); phi=prod(p*(p-1) for p in ps)
F={p:{(W//(p*p)*j)%(p*p) for j in range(k+1)} for p in ps}
T={p:{(-r)%(p*p) for r in F[p] if r} for p in ps}
f=np.array([all(x%(p*p) not in F[p] for p in ps) for x in range(W)],dtype=np.int64)
P=Q(int(f.sum()),W)
units=[r for r in range(W) if gcd(r,W)==1]
x=np.arange(W,dtype=np.int64)
for H,q in [(32,1),(2,17),(32,17)]:
    s2=0; s1=0
    for r in units:
        counts=sum(f[(x+r*q*q*j)%W] for j in range(1,H+1))
        s2+=int(counts@counts); s1+=int(counts.sum())
    mean=Q(s1,W*phi); var=Q(s2,W*phi)-mean**2
    bound=H*P*(1-P)*Q(W,phi)
    assert mean==H*P and var<=bound
    print('affine',H,q,'mean',mean,'variance',var,'bound',bound)
    if (H,q)==(32,1): v32=var
    if (H,q)==(32,17): assert var==v32
for H,q,r in [(32,1,1),(32,1,3),(2,17,1)]:
    assert H*q*q*r*2<=W
    counts=sum(f[(x+r*q*q*j)%W] for j in range(1,H+1))
    var=Q(int(counts@counts),W)-(H*P)**2
    bound=Q(H*H,4)*P**2*Q(1,32)**(2*len(ps))
    assert var>=bound
    print('coherent',H,q,r,'variance',var,'lower',bound)
def sf(n):
    return n>0 and all(n%(d*d) for d in range(2,isqrt(n)+1))
A=[]
for j in range(1,k+1):
    base=next(a for a in range(1,4*W+1) if a%4==1 and
              all(a%(p*p)==(-(W//(p*p))*j)%(p*p) for p in ps))
    a=base
    while (A and a<=A[-1]) or not sf(2*a) or any(not sf(a+b) for b in A):
        a+=4*W
    A.append(a)
assert all(sf(a+b) for a in A for b in A)
assert all({a%(p*p) for a in A}==T[p] for p in ps)
print('W',W,'density',P,'forbidden',F,'seed',A,
      'pair sums',sorted(set(a+b for a in A for b in A)))
```

Output (set order immaterial):

    affine 32 1 mean 864/35 variance 1978/1225 bound 288/35
    affine 2 17 mean 54/35 variance 14954/42875 bound 18/35
    affine 32 17 mean 864/35 variance 1978/1225 bound 288/35
    coherent 32 1 1 variance 836/245 lower 729/5017600
    coherent 32 1 3 variance 1822/1225 lower 729/5017600
    coherent 2 17 1 variance 368/1225 lower 729/1284505600
    W 1225 density 27/35 forbidden {5: {0, 24, 22, 23}, 7: {0, 25, 26, 1}} seed [3601, 5977, 8353] pair sums [7202, 9578, 11954, 14330, 16706]

The three affine checks enumerate all W*phi(W)=1,029,000 phase/dilation pairs each. The finite example illustrates the exact estimates; the asymptotic obstruction is the written CRT/Fourier argument, not an extrapolation of this small computation. It is not a next-term counterexample.

## 5. Next precise analytic target (not proved)

The exact variance identity isolates the failure of simple averaging in the low-frequency part of the spectrum. A plausible next target is relative rather than absolute discrepancy: bound the aggregate Fourier mass within distance 1/H of zero, plus the Dirichlet-weighted mass outside it, by a sufficiently small multiple of Pi^2, uniformly for actual seed profiles and after multiplication of the frequency by q^2. Such a bound would give most-phase control, but a uniform next-term theorem would still need to handle exceptional phases, particularly X=M. The coherent mode above shows that one cannot demand density-linear variance or negligible absolute error for all H in this step. No new uniform gap bound is claimed; the previous 4 sqrt(2) additive upper-budget coefficient remains the proved research bound.
