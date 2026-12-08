# Density-adaptive tail transfer and CRT-compatible divisor switching

**Status: written proof, self-checked; not Lean-checked or externally refereed.** This is a constructive follow-up to CONDITIONED-FOURIER-BARRIER.md and SHORT-MODULUS-DUAL-BARRIER.md. No solution of #1103, priority claim, or upstream PR. The Bonferroni estimates are inputs from Theorem G, not re-formalized here.

## Result

Use the original parameters K=k+1, z=ceil(sqrt(2K)), w=4K, W=prod_{p<=z}p^2, Pi=prod_{z<p<=w}(1-f_p/p^2), R the original Bonferroni rounding budget, D=W/Pi. Let X>=M be an integer window start. Define J=2^{pi(z)}, Y=ceil(32K/Pi), and

    A0 = R(1+K pi(Y)) + 32 K^2 J/Pi + K,
    B0 = 3 K J^(1/3).

For every positive integer H, the number of legal extensions in (X,X+H] in the original fixed legal class modulo W is at least

    H/(2D) - A0 - B0 (X+H)^(1/3).

In particular, if

    H >= 8D A0 + 8D B0 X^(1/3) + (8D B0)^(3/2),

there are at least H/(8D)>0 legal extensions. All estimates are uniform over seed and start. With t=sqrt(k)/log(k+2), the original Chebyshev estimates give Pi^(-1), J, K = exp(O(t)), so the sufficient length is

    H <= exp(O(t)) W (R + sqrt(W) + X^(1/3))

after taking the ceiling of the displayed sufficient length. Compare the earlier sufficient length of order K^2 R^2 W^2/Pi^2 + K W sqrt(X)/Pi. The new tail-transfer length is linear rather than quadratic in R, and the power of X falls from 1/2 to 1/3. No new primes are added to the Bonferroni range. This improves the explicit dependence on both losses but does NOT change the worst-case exp(O(sqrt(k))) order in k, because W and R individually remain exp(Theta(sqrt(k))) in the worst case.

The proof works for any product W of distinct prime squares and any finite core of sieved primes disjoint from W, provided the lower and conditioned upper estimates below and the stated tail parameters hold. For the saturation-update variant, replace K by F=2k+1, use its z,w,Pi,R, and use the forms x, x+a, x-a; the same proof applies, even when a form is 0 mod some p^2 in W.

## 1. Input estimates

In the notation of Theorem G, the old odd and even Bonferroni inequalities give:

    S >= (7/8) H Pi/W - R,

where S counts x in the fixed class mod W passing the core primes z<p<=w. For every prime q>w and residue c mod q^2, the corresponding count with the additional condition x=c mod q^2 is at most

    (9/8) H Pi/(W q^2) + R.

These estimates hold for every H, not just when W q^2<=H; the elementary CRT error is still valid for short intervals. Every tail prime forbids at most K residues and K sum_{q>w} q^(-2)<=1/4. The original proof charges the conditioned remainder R for up to sqrt(H) primes. That is unnecessary.

## 2. Switching lemma

Let W be a product of distinct prime squares, J=2^{omega(W)}, b an integer, X,H,T integers with H,T>=1, and c an integer with X+c>=0. Write B=X+H+c, d=gcd(b+c,W), V=W/d. Then the number of pairs (x,q) of integers with

    X<x<=X+H, x=b mod W,
    q>T, gcd(q,W)=1, q^2 divides x+c

is at most

    J [ 2H/(WT) + B/(d T^2) ].

Proof. Put m=(x+c)/q^2. It is a positive integer <=B/T^2, and gcd(m,W)=d since q is a unit modulo W. Thus m=d j with j>=1 and gcd(j,V)=1. The congruence becomes

    q^2 = ((b+c)/d) j^(-1) mod V.

The right-hand side is a unit modulo V: gcd((b+c)/d,V)=1. A unit has at most two square roots modulo an odd prime or odd prime square, and at most two modulo 2 or 4. By CRT there are at most J roots modulo V (also valid for V=1). The admissible q interval has length at most

    sqrt(B/m)-sqrt((B-H)/m) <= H/sqrt(B m).

Each root class contributes at most 1 + H/(V sqrt(B m)) integers. Summing over j<=B/(d T^2), and using sum_{j<=U} j^(-1/2)<=2 sqrt(U), gives

    J B/(d T^2) + 2J H/(V d T)
    = J B/(d T^2) + 2J H/(W T).

No hypothesis that d is squarefree is used. The factor W survives the divisor switch exactly because m is a multiple of d. This is the main technical gain over discarding the progression when estimating the far tail. QED.

## 3. Three tail ranges

Choose

    Y = ceil(32K/Pi),
    T = ceil(max(32KJ/Pi, (J(X+H))^(1/3))).

Then T>=Y>=w.

(i) w<q<=Y: use the conditioned upper sieve. By union bound, this costs at most

    (9/8) H Pi/W * K sum_{q>w} q^(-2) + K R pi(Y)
    <= (9/32) H/D + K R pi(Y).

(ii) Y<q<=T: no conditioned sieve. Raw CRT counts give at most H/(Wq^2)+1 per forbidden residue, hence total at most

    K H/(W Y) + K T <= H/(32D) + K T.

(iii) q>T: every ordinary violation is q^2 dividing one of the K positive forms x or x+a (a in A), since q is odd. For each form B<=2(X+H). Switching and d>=1 bound the total by

    2KJ H/(WT) + 2KJ(X+H)/T^2
    <= H/(16D) + 2K J^(1/3)(X+H)^(1/3).

In the saturation version, use F forms including x-a; positivity holds for x>X>=M, and the same bound on B holds. In both versions we count pairs, so repeated hits only increase the upper bound.

Subtract from S. The main coefficient is 7/8-9/32-1/32-1/16=1/2. Since

    T <= 32KJ/Pi + J^(1/3)(X+H)^(1/3)+1,

the legal count is at least H/(2D)-A0-B0(X+H)^(1/3), as claimed.

Finally (X+H)^(1/3)<=X^(1/3)+H^(1/3). The sufficient H in the Result makes each of the three terms A0, B0 X^(1/3), B0 H^(1/3) at most H/(8D). The count is at least H/(8D)>0. QED.

## 4. Parameter accounting and what remains

The new conditioned range stops at Y=ceil(32K/Pi)=exp(O(t)), not sqrt(H). Its cost is R(1+K pi(Y)) <= R exp(O(t)). This is an explicitly bounded multiplier; neither the cutoff w of the core sieve nor its R has been increased. The divisor switching factor J=2^{pi(z)} is also exp(O(t)). Expanding the sufficient H gives

    O(W R K^2/Pi^2 + W K^2 J/Pi^2
       + (K W/Pi)^(3/2) J^(1/2)
       + K W J^(1/3) X^(1/3)/Pi).

This proves the claimed scaling. The large-prime stage no longer squares the Bonferroni budget or requires the old square-root tail error. It also separates the input required for a future improved sieve: the conditioned upper estimate is needed only for w<q<=Y, and an aggregate remainder over those actual forbidden residues suffices in place of a per-class remainder. The previous Fourier and short-modulus dual barriers still apply to attempts to obtain that estimate by the methods they exclude.

The new gap theorem alone still yields greedy growth exp(O(sqrt(k))). The target exp(O(t))(1+M^theta) remains open. In particular the first term still contains W R, and this note does not claim to remove either individually. For M sufficiently large relative to exp(sqrt(k)), the smaller power of M can absorb both costs; this is not a uniform resolution for smaller M.

## 5. Computation (sanity check, not evidence needed for proof)

The following exact replay checked the switching inequality on 636 finite cases, including composite q and classes with nontrivial gcd with W. It is not a finite counterexample or a computation of actual seed gaps.

```python
from math import gcd, isqrt
from fractions import Fraction
W = 4*9*25
cases = 0
for b in range(0,W,17):
    for c in (-19,0,7,60):
        for X,H,T in [(20,4000,7),(100,12000,13),(1000,20000,23)]:
            B=X+H+c; d=gcd(b+c,W); J=8
            actual=sum(1 for x in range(X+1,X+H+1) if x%W==b
                       for q in range(T+1,isqrt(x+c)+1)
                       if gcd(q,W)==1 and (x+c)%(q*q)==0)
            bound=Fraction(2*J*H,W*T)+Fraction(J*B,d*T*T)
            assert actual<=bound
            cases+=1
print('divisor-switch bound checked:',cases,'finite cases')
```

Executed output: `divisor-switch bound checked: 636 finite cases`.
