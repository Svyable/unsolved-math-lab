# Bounty research pass — 2026-12-09 Chicago / Dec 10 UTC

Operating standard: https://github.com/Svyable/formal-conjectures/blob/research/gap-hunt-standard/AGENTS.md (commit 92cd0a68d8d51306484204dfd03d5b0c56120475).
Claim: bounded #770-three prime-exponent attack in this private branch; no public claim or submission.

## Queue
1. #770-three: https://conjectures.io/problems/erdos770-erdos-770-variants-three — exact target below.
2. #930: https://conjectures.io/problems/erdos930-erdos-930 — task fc-v2-erdos930-erdos-930-6b0d4e251e06f681514a9e97-formalized; fixed positive r, exists k, all ordered disjoint positive intervals length >= k have product not IsPower. For disproof fix r and construct arbitrarily long intervals; a single square is not enough. Check existing research/930-82-reductions before work.
3. #30: verify exact bundle and prior work before attack.
4. #936 cluster: conditional abc gate, verify exact hypotheses and novelty before submission.
Prices from user snapshot are provisional; cached website views disagree and are not a live price confirmation. No bounty presently earned.

## Spec
Target: {n | Erdos770.h n = 3}.Infinite
Source type SHA256 ef7d01ae0acf041a9b470b3f6bf218fb1f7aafdcc0142e0b63259ca375198d21.
Disproof bundle fc-v2-variants-three-7102613d8687c68b76796f61-counterexample.
Source: https://github.com/Svyable/formal-conjectures/blob/research/gap-hunt-standard/FormalConjectures/ErdosProblems/770.lean (blob 8bb7d2b43d3a6261dc7a934c2d9ada4dad8175fd).
Backwards skeleton: infinitely many prime exponents with gcd(2^ell-1,3^ell-1)=1 -> infinitely many h=3. Bridge: 3 is admissible in sInf exactly when gcd of the two values is 1; all admissible ENat values exceed 2. Formal proof still needed. Restricting to primes is sufficient, not necessary.

## Written attack (not Lean certified)
For odd prime ell, a common prime divisor q is neither 2 nor 3. Both multiplicative orders divide ell, and neither order is 1 (q cannot divide 2-1 or 3-1). Thus both equal ell, and ell divides q-1. Since q is odd, q=2k ell+1 for positive integer k.
Conversely, a prime q with both orders ell is a common divisor.
For k=1 and q prime, both orders equal ell exactly when both bases are quadratic residues mod q, since the square subgroup has prime order ell and neither base is the identity. By quadratic reciprocity, q=23 mod 24 is necessary and sufficient (q=2ell+1=3 mod 4); equivalently ell=11 mod 12. This explains a substantial small-index obstruction.

Finite-index escape lemma: for any K>=1 choose distinct primes p_k>2K+3, 1<=k<=K. CRT gives a residue a modulo M=product p_k with a=-inverse(2k) modulo p_k. gcd(a,M)=1. Dirichlet gives infinitely many prime ell congruent to a mod M. For ell>max p_k, every 2k ell+1 is a proper multiple of p_k and hence composite. Thus along infinitely many prime exponents no common prime divisor can have index k<=K. This proves any fixed-index sieve cannot resolve the prime-exponent obstruction. It does not establish simultaneous avoidance of all indices; K is fixed before ell. No novelty claim.

## Exact experiment
Run the accompanying Python standard-library replay. Observed 1228 odd prime exponents <=10000, 111 with nontrivial gcd, 1117 coprime. First failures ell=11,23,43,83,131,179,191,239,251,359. No statistical independence assumed.

## Ranked frontier
1. Find uniform tail control on simultaneous-order primes beyond the finite-index sieve. A sufficient statement is infinitely many prime ell for which none of the primes q=2k ell+1 (all k) has both orders ell. A quantitative bound on bad ell after a CRT restriction would be decisive if it leaves an unbounded set.
2. Formalize the h=3 bridge and order lemma using existing Mathlib API.
3. Check prior art and novelty (including source discussion; web access to full forum was blocked). Do not present the elementary CRT lemma as novel.
Certification: written arguments only; no Lean executable found in local environment; no axiom audit. No full solution or certified reduction. Preserve replay and this gap; do not submit.
