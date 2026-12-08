# Middle-band transfer at the target scale

Status: **written conditional reduction**, not Lean-checked or externally reviewed. MID below is OPEN. No solution or priority claim. Uses Theorem G and DENSITY-ADAPTIVE-TAIL-TRANSFER.md.

## Parameters

For any size-k positive squarefree-sum seed A, M=max A, put K=k+1, t=sqrt(k)/log(k+2), z=ceil(sqrt(2K)), w=4K. For odd p write F_p={0} union (-A mod p^2), f_p=|F_p|, g_p=f_p/p^2. Set

    y=max(2,floor(z/log(k+2))), v=min(w,ceil(z log(k+2))),
    W0=prod_{p<=y} p^2, B={primes y<p<=v}, P={primes v<p<=w}.

Choose a legal class b mod W0 by CRT. Define

    alpha=prod_{p in B}(1-g_p), Pi=prod_{p in P}(1-g_p),
    lambda=sum_{p in P}g_p, delta=alpha Pi, eta=exp(-3lambda)/8,
    m=least odd integer >=e^2 lambda+3,
    R=sum_{j=0}^{m+1}(sum_{p in P}f_p)^j/j!, Y=ceil(32K/delta).

For J subset P, |J|<=m+1, let d_J=prod_{p in J}p. The ONLY extra moduli required are D=d_J^2 l^2, where l=1 or a prime w<l<=Y. Let C_B(X,H;D,c) count x in (X,X+H] with x=b mod W0, x=c mod D, passing all B tests.

**MID (unproved sufficient input).** There exists E>=1, E<=exp(Ct) for some absolute C, such that for all integers X>=M, H>=1, and the indicated D,c,

    |C_B(X,H;D,c)-H alpha/(W0 D)| <= eta H alpha/(W0 D)+E.

**Proposition (proved conditional reduction).** MID implies a legal term in every window above X>=M of sufficient length exp(O(t))(1+X^(1/3)); in particular the desired gap with theta=1/3. The implied constant may depend on C. All outer costs and conditioning moduli are target-scale.

## Proof

1. Chebyshev and partial summation give log W0=O(t), lambda=O(1+t/log(k+2)), m=O(1+t/log(k+2)). When v=w the high block is empty. Since sum f_p<=Kw, log R=O((m+1)log(k+2))=O(t). Admissibility gives g_p<=min(K/p^2,5/9); there are O(t) primes <=z and sum_{p>z}K/p^2=O(t). Using -log(1-g_p)<=3g_p gives delta^(-1)=exp(O(t)). Therefore Y, w^{2(m+1)}Y^2=exp(O(t)); the latter bounds every D. Also eta^(-1)=exp(O(1+t/log(k+2))). B may contain Theta(sqrt(k)) primes, not merely O(t); its weighted density cost is O(t).

2. Imposing high hits at all p in J gives prod f_p disjoint classes by CRT. With optional l-class, MID bounds the error in their total count by eta (H alpha/(W0 l^2)) prod g_p + E prod f_p. Apply odd m and even m+1 Bonferroni to middle survivors. Since g_p<1/2 in P, Pi>=exp(-2lambda); e_j(g)<=lambda^j/j! and the choice of m imply e_{m+1},e_{m+2}<=Pi/8. The total relative-error contribution is at most eta exp(lambda) H alpha/(W0 l^2) <= H delta/(8W0 l^2). Additive contributions are at most ER. Hence the through-w survivor count S and its restriction S_l,c obey

    S >= (3/4) H delta/W0 - ER,
    S_l,c <= (5/4) H delta/(W0 l^2) + ER (w<l<=Y).

The exp(3lambda) amplification explains why a fixed relative tolerance in MID is not enough for this particular signed transfer. No maximum-gap-only input is substituted for conditional counts.

3. Put D0=W0/delta, J0=2^{omega(W0)}, T=ceil(max(32KJ0/delta,(J0(X+H))^(1/3))). Then T>=Y. Near tail w<l<=Y: sum the conditioned upper estimates over at most K forbidden residues at each l, using K sum_{l>w}l^(-2)<=1/4. Middle tail Y<l<=T: use ordinary CRT counts H/(W0 l^2)+1. Far tail l>T: apply the divisor-switching lemma from DENSITY-ADAPTIVE-TAIL-TRANSFER.md to each of the K positive forms x and x+a (a in A), with B<=2(X+H), gcd>=1. The three losses are at most

    (5/16)H/D0 + KER pi(Y),
    H/(32D0) + KT,
    H/(16D0) + 2K J0^(1/3)(X+H)^(1/3).

Subtracting from S leaves at least H/(4D0)-A0-B0(X+H)^(1/3), where

    A0=ER(1+K pi(Y))+32K^2 J0/delta+K,
    B0=3K J0^(1/3).

All of D0,A0,B0=exp(O(t)) by step 1 and MID. The ceiling of

    16D0 A0 + 16D0 B0 X^(1/3) + (16D0 B0)^(3/2)

makes each of A0, B0 X^(1/3), B0 H^(1/3) at most H/(16D0). The legal count is >=H/(16D0)>0 using cube-root subadditivity. QED.

## Restricted unconditional corollary

If a seed satisfies Lambda=sum_{y<p<=w}g_p <= C1(1+t/log(k+2)) for a fixed C1, the target gap exp(O(t))(1+M^(1/3)) holds without MID. Fix W0 and use ordinary Bonferroni on all remaining primes through w, m least odd >=e^2 Lambda+3. Here g_p<=5/9, so the product is >=exp(-3Lambda); e_j<= (e Lambda/j)^j<=exp(-j) for j>=e^2 Lambda, giving the same product/8 truncation errors for j=m+1,m+2. The rounding budget is exp(O((1+Lambda)log(k+2)))=exp(O(t)). Apply the density-adaptive tail-transfer lemma directly. Constants may depend on C1. This criterion fails on worst-case genuine profiles and is not an assertion about all seeds.

## Scope

The outer CRT and rounding costs are both reduced to target scale, including conditioning on high-prime products and one near-tail prime square. The remaining middle-band interval estimate is unproved; its full CRT period and support-modulus obstacles have not disappeared. The earlier Fourier lower certificate is not itself a contradiction to MID's relative tolerance (it is exponentially small relative to the main term). The short-modulus pointwise sieve barrier still applies. No computation or finite witness claimed. No bound on M from profile realizability required. No Lean changes or upstream PR.
