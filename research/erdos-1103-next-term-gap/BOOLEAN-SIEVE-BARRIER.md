# A Boolean-sieve absolute-rounding barrier for Erdős #1103

**Status:** written proof, self-checked, not Lean-verified or independently refereed. No solution or priority claim. Research branch only. This is an obstruction to a class of sieve proofs, not a lower bound on actual next-term gaps or actual interval discrepancy.

## 1. Source and scope

Pinned inputs:
- [Theorem G and Lemma S](https://github.com/Svyable/unsolved-math-lab/blob/b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857/research/erdos-1103-next-term-gap/NEXT-TERM-GAP.md).
- [Referee audit](https://github.com/Svyable/unsolved-math-lab/blob/b9bd6a2eee22dc9cd0c2dc288fb13708c9cb3857/research/erdos-1103-next-term-gap/REFEREE-GAP.md), especially finite-profile realization and the lower bound on the particular Bonferroni R.
- [Quantitative saturation](https://github.com/Svyable/formal-conjectures/blob/472592c77ba55a4e2c2043690605c3556be58826/research/erdos-1103/QUANTITATIVE-SATURATION.md).

The desired scale is exp(O(sqrt(k)/log(k+2)))(1+M^theta), theta<1 fixed. The present note does not attain it. It shows that replacing ordinary Bonferroni by arbitrary pointwise Boolean sieve weights does not remove the exp(O(sqrt(k))) absolute rounding loss. No interval-counting formalization is attempted.

## 2. Exact finite lemma

Let P be a finite set, let Y_p be independent Bernoulli(g_p) variables with 0<g_p<1, and put Pi=product_P(1-g_p). Let f_p>=1 be real weights (in the application, numbers of forbidden residues). For a real multilinear polynomial
    V(y)=sum_{J subset P} c_J product_{p in J} y_p,
define its absolute rounding norm
    N(V)=sum_{J subset P} |c_J| product_{p in J} f_p.

Let B be a subset of P of size n>=1, f_* = min_{p in B} f_p, rho=min_{p in B} g_p/(1-g_p). Let t be an integer with 1<=t<=n.

**Lower weights.** If t/n<=rho, V(y)<=1_{y=0} on the entire Boolean cube, and E V>=eta Pi for some 0<eta<=1, then
    sum_{J subset B, |J|=t} |c_J| >= eta binom(n,t),
    N(V) >= eta binom(n,t) f_*^t.

**Upper weights.** Fix C>=1. If t/n<=rho/C, V(y)>=1_{y=0} on the entire cube, and E V<=C Pi, then
    sum_{J subset B, |J|=t} |c_J| >= binom(n,t)/C,
    N(V) >= binom(n,t) f_*^t/C.

In particular these are necessary conditions on the coefficients of *every* polynomial of the indicated type, even if it has unrestricted degree. They are not claims that the actual error attains this norm.

### Proof

First restrict to B by setting all coordinates outside B to zero. Write V_B for that restriction and Pi_B=product_B(1-g_p), Pi_out=Pi/Pi_B. For a lower weight, on every other outside configuration V<=0. Thus E V <= Pi_out E V_B, whence E V_B>=eta Pi_B. For an upper weight the opposite inequality holds because V>=0 on every other outside configuration, so E V_B<=C Pi_B. The pointwise inequalities on B are preserved. The coefficients of V_B are exactly the original c_J with J subset B. No loss involving Pi_out is introduced.

Identify a Boolean vector on B with its support S. Its independent probability is
    mu(S)=Pi_B product_{p in S} g_p/(1-g_p).
Define a signed measure on supports by
    sigma(S)=(-1)^j binom(t,j)/binom(n,j) if j=|S|<=t,
    sigma(S)=0 otherwise.
Its total mass is sum_{j=0}^t (-1)^j binom(t,j)=0.

For 1<=j<=t, binom(t,j)/binom(n,j)<= (t/n)^j (multiply the j individual ratios). Thus if t/n<=rho, mu(S)>=Pi_B |sigma(S)| for all S, including equality at the empty support. Consequently mu_minus=mu-Pi_B sigma is a probability distribution with mu_minus(empty)=0. Under the stronger t/n<=rho/C, for j>=1 we also have C(t/n)^j<=rho^j because C>=1. Hence mu_plus=mu+C Pi_B sigma is a probability distribution: nonempty negative perturbations are dominated by mu, and the empty mass increases to (1+C)Pi_B.

For J subset B, s=|J|<=t, count supports containing J:
    sum_{S superset J} sigma(S)
      = sum_{j=s}^t (-1)^j binom(t,j) binom(n-s,j-s)/binom(n,j)
      = (-1)^s binom(t,s)/binom(n,s)
          * sum_{u=0}^{t-s} (-1)^u binom(t-s,u).
This is zero for s<t and (-1)^t/binom(n,t) for s=t. For s>t the sum is zero by the support cutoff. In particular the perturbation annihilates every monomial except those of degree exactly t, for which all the signed moments are identical.

Write D=sum_S sigma(S)V_B(S). Then
    D = (-1)^t/binom(n,t) * sum_{J subset B, |J|=t} c_J.

For a lower weight, E_{mu_minus} V_B<=0 (the all-zero vector has zero mass). Therefore
    Pi_B D=E_mu V_B-E_{mu_minus} V_B>=eta Pi_B.
So |D|>=eta, and the triangle inequality proves the asserted coefficient and norm bounds.

For an upper weight, E_{mu_plus} V_B>=(1+C)Pi_B, whereas E_mu V_B<=C Pi_B. Hence
    C Pi_B D>=Pi_B.
This yields |D|>=1/C, and the triangle inequality proves the upper coefficient and norm bounds. QED.

## 3. Application to genuine seeds

Let K=k+1, z=ceil(sqrt(2K)), w=4K, and let B be the primes z<p<=2z, for sufficiently large k so B lies in the existing medium-prime range. For every p in B choose a set T_p of exactly k nonzero residues modulo p^2 with no opposite pair. This is possible because (p^2-1)/2>=k. The referee audit §2 realizes these simultaneous finite profiles on an actual squarefree-sum seed of exactly k positive integers; there is no bound on the maximum M in that realization and none is asserted here.

For ordinary extension legality, F_p={0} union (-T_p), so f_p=K. For p in B, g_p=K/p^2<1/2 and, since z<=sqrt(2K)+1, g_p>=1/18 for K>=2. Thus rho>=1/17. By the prime number theorem n=|B| is Theta(sqrt(k)/log(k+2)). For lower weights with fixed eta>0, take t=floor(n/20). For upper weights with fixed C>=1 take t=floor(n/(20 C)). These satisfy the lemma for all sufficiently large k.

The exact lower bound on N is at least eta K^t for lower weights, and K^t/C for upper weights. Hence log N=Omega(sqrt(k)) in either case. This is a lower bound on the absolute rounding norm, not on actual discrepancy.

Other primes can be in P, including small primes if they are represented by Boolean indicators with probabilities strictly between zero and one; the restriction argument in §2 introduces no additional density penalty. Alternatively the small-prime stage can already have been fixed by CRT and B used just in the medium sieve. The result is independent of the size of that CRT modulus. For the saturation variant the same argument applies with F=2k+1, z=ceil(sqrt(2F)), and f_p=F on B when the residues are distinct (the forbidden set is {0} union T_p union (-T_p)); the finite-profile realization again supplies such seeds.

## 4. The conditioned interval calculation

Let W be any fixed modulus coprime to all p in P, and let b be one class mod W. Take an extra prime ell outside P with gcd(ell,W)=1 and any residue c mod ell^2. Let Q=W ell^2 (or W without conditioning; W=1 is allowed). In a window I=(X,X+H] the count of points in the prescribed class mod Q which are bad at all primes of J is
    H/Q * product_{p in J} g_p + E_J,
    |E_J| <= product_{p in J} f_p.
This is the existing CRT estimate, not a new interval-counting lemma. Summing the pointwise polynomial gives the independent main term H/Q E V and error sum_J c_J E_J. The triangle-inequality budget N(V) is exactly the norm in §2. The lemma forces that budget to be exp(Omega(sqrt(k))) on the constructed profiles, even when W=1, and even if the coefficients are chosen separately for each ell,c,Q,X,H as long as the full-cube pointwise and fixed relative mean requirements hold.

Thus conditioning does not restore the desired exp(O(sqrt(k)/log(k+2))) absolute budget. For large ell a direct estimate of at most one hit per class may still be used as in Theorem G; the lemma says nothing against that. It addresses the intermediate range in which one wants the product-model upper count plus a small uniform additive error. Multiplying block weights or optimizing coefficients without going beyond this absolute-error framework cannot fix the issue.

## 5. What is and is not ruled out

Proved: a Boolean-polynomial weight valid on the full cube, with a fixed-fraction lower main term or fixed-factor upper main term, has a large absolute termwise CRT error budget on some genuine seeds. The statement is unchanged if the small-prime CRT cost is eliminated or the Boolean weight is evaluated after an additional coprime prime-square condition.

Not proved: that actual signed discrepancies sum to a large error, that no better discrepancy theorem exists, that Lemma S is false, or that these seeds have small enough M to refute any proposed M-dependent bound. The finite-profile realization gives no useful upper control on M. This is a barrier to the method, not the desired gap inequality.

The natural next analytic route is to control the signed sum directly, for example by harmonic analysis on the actual residue indicators, or to use a weight that depends on residue-level arithmetic rather than just bad-prime bits. An interval-specific weight valid only on the configurations actually realized in that interval also escapes the hypothesis. None of those routes is established here.

No computation or heuristic was used to establish the lemma. The signed measure is an explicit symbolic construction for all n,t; no finite witness or numerical replay is needed. External asymptotic input: the prime number theorem, and the finite-profile realization from the pinned referee audit.
