# Erdős 677: length seven — period-60 and the modular wall

Status: Lean proof candidates committed with a dedicated exact-head audit. No successful build is claimed until that audit passes. No new length-seven collision exclusion is claimed.

Write P(n)=∏_{i=1}^7(n+i), L(n)=lcm(n+1,...,n+7), n≥0. For each prime p the p-adic valuation of P/L is the sum over k≥1 of (number of multiples of p^k in the block minus its indicator of being positive). A prime power >6 contributes zero. Thus, with c_d(n)=floor((n+7)/d)-floor(n/d),

D(n)=P(n)/L(n)=2^(c_2+c_4-2) 3^(c_3-1) 5^(c_5-1).

All counts repeat modulo 60; the 12 possible defects and 22 ratios >1 are in SevenPeriod60.lean. These reproduce the published length-seven reduction, not a novelty claim. For m≥n+7 equality of LCMs requires D(m)/D(n)=P(m)/P(n)>1.

## Exact LCM transport (candidate, pending compiler audit)

SevenLcmBridge.lean imports Lean core only. It defines the actual interval product and recursive Nat.lcm, with a divisibility specification for the entire interval.

The proof proceeds without assuming the prime-power formula:

1. GCD distributes over LCM, proved from core coprime decompositions.
2. Appending n+k+1 to the LCM introduces the exact correction gcd(L(n,k),n+k+1). Induction gives P(n,k)=C(n,k)L(n,k).
3. For 1<=i<j<=7, the distance j-i divides 60. Euclidean invariance gives gcd(n+60+i,n+60+j)=gcd(n+i,n+j).
4. Distributing GCD over the previous LCM proves that C(n,7) has period 60.
5. Kernel evaluation on Fin 60 identifies C(n,7) with D(n). Periodicity then transports the identity to every natural n.

Named endpoint: product_eq_defect_mul_lcm, with the exact collision equivalence collision_iff and the semantic twelve-value certificate defect_mem_values. Controls include n=0 (P=5040, L=420, D=12), failure of period 30, and failure of cloning the length-seven correction to length eight.

The workflow checks the PR head explicitly with Lean 4.36.0, warningAsError, no unproved placeholders or native computation shortcuts, and eighteen named standard-axiom reports. The local environment disconnected during the first attempted replay; the GitHub audit is the verification gate.

This closes the *specification* gap between the correction expression and actual LCMs only if the named proofs compile. It does not eliminate any of the twenty-two nontrivial ratio classes.

## Why ordinary modular pruning fails (written proof)

For every r,s modulo 60 and every positive integer M, there exist arbitrarily large n≡r (mod 60), m≡s (mod 60) with m≥n+7 and both P(n),P(m) divisible by M. For each prime power p^e || M, gcd(p^e,60) is at most 5 (one of 1,2,3,4,5). Choose i∈{1,...,7} with r+i≡0 modulo that gcd, then impose n≡-i modulo p^e. This is compatible with n≡r mod 60. Generalized CRT combines the constraints; repeat for s and m. Add multiples of lcm(M,60) independently to make both positive and ensure disjoint blocks.

Consequently the congruence D(n) P(m) ≡ D(m) P(n) (mod M) always has solutions in *every* residue pair, including each of the 22 ratio classes. This is true for any finite collection of moduli combined into one modulus. It does not establish a global integer collision, nor rule out stronger arithmetic constraints (e.g. primitive/unit reductions or approximation bounds).

Next flip: control normalized p-adic units or rational approximations to (D(m)/D(n))^(1/7) with the correct nonzero error and uniform exponent. Avoid counting trivial modular zero roots as progress.

Reference: Thomas Julsgård, arXiv:2612.03214 (2026), outside claim for lengths five/six and length-seven finite cutoff; not treated as a peer-reviewed resolution. No outside code copied. Local independent exact arithmetic enumeration recovered the ratio list. The new exact-LCM transport is a proof candidate pending its named compiler audit; the generalized CRT obstruction remains a written proof.
