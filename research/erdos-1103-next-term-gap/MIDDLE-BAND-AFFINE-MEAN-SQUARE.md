# Middle-band affine mean-square theorem

**Status: written proof, not Lean-checked or externally refereed.** Follow-up to MIDDLE-BAND-TRANSFER.md. This proves a target-scale averaged version of its open MID estimate, not uniform MID or a next-term gap theorem. No upstream PR, no priority claim. No computational evidence is used.

## 1. Arbitrary-profile affine variance

Let B be any finite set of odd primes, m_p=p^2, T=prod_{p in B} m_p. Let F_p be any forbidden set mod m_p of density g_p<1; let a_p=1-g_p and alpha=prod a_p. Write f_p=1_{outside F_p}. Fix any integers s,b with gcd(s,T)=1. Draw A uniformly from (Z/TZ)^* (a multiplier, NOT the seed), independently of a uniform phase u mod T. Put

    f_A(t)=prod_{p in B} f_p(A^(-1)(b+s t) mod m_p),
    C_N(A,u)=sum_{j=1}^N f_A(u+j).

For every positive integer N,

    E_{A,u} |C_N-N alpha|^2
       <= alpha^2 N [prod_{p in B}(1+(p/(p-1)) g_p/a_p)-1].       (1)

In particular for legal-extension forbidden sets of a squarefree-sum seed, g_p<=5/9, so the right side is at most

    alpha^2 N exp((27/8) sum_{p in B}g_p).

This holds for **each** initial residue profile, not a random-profile assumption. Averaging over A simply rotates each local profile by an independently uniform unit. In the ordinary seed problem F_p={0} union (-R_p); the rotated profiles remain admissible with unchanged cardinalities, and finite-profile realizability (REFEREE-GAP.md §2) makes each of them a genuine seed profile. It does not give a bound on that seed's maximum. The result also holds for independent unit-invariant distributions of local profiles of fixed cardinality by the same proof.

## 2. Proof

Use normalized Fourier transforms on each Z/m_p Z and Z/TZ. For e=1,2 define normalized local conductor energies

    U_{p,e}=a_p^(-2) sum_{freq of exact conductor p^e} |hat f_p(freq)|^2.

Parseval and f_p^2=f_p give U_{p,1}+U_{p,2}=g_p/a_p. Multiplication by a unit permutes frequencies of each exact conductor transitively; averaging over the local component of A therefore makes the expected squared local coefficient of a frequency of conductor p^e equal to

    a_p^2 U_{p,e}/phi(p^e).

For zero frequency it is a_p^2. The affine shift contributes only a unit phase and s is a unit, so the formula is unchanged for any fixed s,b. Local unit multipliers are independent by CRT.

For a nontrivial frequency of exact conductor Q=prod_{p in J}p^{e_p}, J nonempty, CRT factorization consequently gives

    E_A |hat f_A(freq)|^2
      = alpha^2 prod_{p in J} U_{p,e_p}/phi(p^{e_p}).

The interval kernel is K_N(freq)=sum_{j=1}^N exp(2pi i j freq). For Q>1,

    sum_{h=1}^{Q-1}|K_N(h/Q)|^2 = r(Q-r)<= Q N,

where r=N mod Q: full periods contribute zero at every nonzero frequency, and Parseval for the remaining r points gives the identity. In particular the same upper bound holds if restricted to exact conductor Q.

Apply Parseval to C_N-N alpha over u, then average over A. Group frequencies by J and the exponents e_p; use the kernel bound Q N. The result is at most

    alpha^2 N sum_{nonempty J} prod_{p in J}
      [sum_{e=1,2} p^e U_{p,e}/phi(p^e)]
    = alpha^2 N [prod_p (1+(p/(p-1))g_p/a_p)-1].

For odd p, p/(p-1)<=3/2 and a_p>=4/9 in the seed application, giving the stated exponential bound. QED.

The conductor-p strata are essential: uniform units do not act transitively on ALL nonzero frequencies mod p^2. Grouping by exact conductor cancels precisely the correct modulus factor from the interval kernel, without introducing a log p per prime.

## 3. Simultaneous conditioned MID at target scale, in probability

Use the parameters W0,B,P,D,alpha,eta,Y,m,t of MIDDLE-BAND-TRANSFER.md (t=sqrt(k)/log(k+2)). Fix arbitrary admissible profiles at every prime under consideration. Randomly rotate only the B profiles by the multiplier A above; keep all others, the legal class b0 mod W0, and all local cardinalities fixed. Thus the permitted family of D=d_J^2 l^2 and eta is unchanged.

For a fixed positive integer physical length H, draw X uniformly modulo L*T, where L=lcm_{permitted D}(W0 D). All factors of L are outside B, so gcd(L,T)=1. X here is a phase, not the maximum of any realized seed. For each D and c mod D let s=W0 D and b_c be its combined CRT residue with b0. Given X mod s, the candidate progression indices form N consecutive integers with N=floor or ceil(H/s); the starting index u=floor((X-b_c)/s) is uniform mod T, because L/s is an integer coprime to T. Thus (1) applies conditional on X mod s, with the same fixed A independent of X.

Let C_B count middle survivors in this progression, and mu=H alpha/s. If eta H/s>=2, then |N alpha-mu|<=alpha<=eta mu/2 and N<=2H/s. Markov applied to the squared error in (1) gives

    Pr_{A,X}(|C_B-mu|>eta mu)
       <= 8 V s/(eta^2 H),                         (2)

where V=prod_{p in B}(1+(p/(p-1))g_p/a_p). The estimate is valid for every c, including actual forbidden tail classes. It holds even though the profile rotation is shared across all conditions.

For the entire family, a union bound gives

    Pr(some conditioned comparison fails)
       <= 8 V W0/(eta^2 H) sum_{permitted D} D^2.    (3)

No bound on the LCM L is used to estimate this probability; L is only a finite averaging domain. The earlier middle-band parameter accounting gives V=exp(O(t)), W0=exp(O(t)), eta^(-1)=exp(O(t)), max D=exp(O(t)), and the number of distinct D is at most (Y+1) sum_{j<=m+1} w^j=exp(O(t)). Consequently the numerator on the right of (3) is exp(O(t)). For every fixed A0>0 there exists an absolute C0 (depending on A0) such that if H>=exp(C0 t), the probability of any failed comparison is <=exp(-A0 t). The condition eta H/s>=2 holds with the same enlarged C0. In these windows the MID comparisons actually hold with zero additive error, simultaneously, including high-prime products and one tail-prime square. By the deterministic Bonferroni transfer in MIDDLE-BAND-TRANSFER.md, the through-w core lower and near-tail conditioned upper estimates hold on the same good pairs.

For example, by a second Markov inequality, for all but exp(-A0 t/2) of the unit multipliers, at most exp(-A0 t/2) of the X phases are bad for this fixed H. This last conclusion concerns relative proportions of CRT phases, not bounded integer representatives or actual seed gaps.

## 4. Scope and next analytic obstacle

The theorem is strong enough to show that there is no *averaged* middle-band rounding problem at the desired scale, even when conditioning simultaneously on all moduli required by the outer transfer. It bypasses both previous barriers because it is a mean-square estimate, not a uniform pure absolute discrepancy or a short-support pointwise majorant/minorant.

It does NOT prove MID for the original profile, the undilated seed, a specified window phase, or simultaneously for all H. The multiplier is a unit modulo T, potentially of size comparable to T; we have no short-step bound. The good-phase set can exclude the actual maximum M. Realizability alone gives no control on M or on the phase of M relative to the finite averaging domain. Nothing here permits choosing a different seed or a distant start in a claim about the next term of a given seed. No worst-case W or R bound is improved. In particular it would be invalid to invoke the tail transfer to conclude the desired next-term gap from (3).

The sharp next question is whether interval ordering yields a deterministic substitute for the conductor-stratified unit averaging in (1), or whether one can find sufficiently short admissible affine probes for a fixed seed and its actual window. The latter requires a short-probe theorem, not another average over the full CRT unit group. No such theorem is claimed here.
