# Exact rough-factor growth at fixed second exponent

## Result and proof

Write N(a,b)=2^a3^b−1, a,b>0. For every H≥0 there exist A>a and c>1 with gcd(A,b)=gcd(a,b), N(A,b)=N(a,b)c, and every prime divisor of c strictly greater than H.

Put m=N(a,b) (positive odd), K=max(mH,b,m), F=K!, A=a+F. Since b divides F, the exponent gcd is unchanged. For every positive odd d≤K, Euler's theorem and phi(d)|F give d|2^F−1. Now
N(A,b)=m+(m+1)(2^F−1).
In particular m divides N(A,b); the quotient c exceeds one. If an odd prime r≤H divides c, then mr divides N(A,b) and mr divides 2^F−1, hence mr divides m, impossible. Prime 2 cannot divide the odd predecessor. This proves the rough extension.

Choosing H at least P(m) makes the new quotient coprime to the entire original prime supply. In general all factorization exponents at primes at most H are preserved exactly. Iterate with the cutoff enlarged to include all current prime factors and the initial H. After k steps the final predecessor retains the entire original m, has at least k additional distinct prime divisors, and all the original valuations up to H are preserved. The exponent b is unchanged and gcd(A,b)=gcd(a,b). If gcd(a,b)=1 and p divides the starting predecessor, then every endpoint remains primitive with order of 2^A3^b modulo p exactly one, and largest prime factor of its successor exactly 3.

The construction controls genuine endpoints and arbitrarily many new primes, not just one modulus or an unweighted incidence. It does NOT prove that all order-one endpoints have a larger prime, nor that infinitely many primes are missing from all primitive directions. The growth statement concerns selected extensions. The elementary argument is independent; no global novelty claim.

## Exact regression executed on Dec 14

63 factorial-period lift cases, 261 prime-window congruences, 12 direct exact-integer lifts using smaller common Euler periods, all passed. Example: starting a=b=1, N=5, H=5, the smaller common period 40 yields A=41 and N=6597069766655=5*19*1201*57820849. This is a direct control of exact multiplicity preservation, not a claim that factorial-sized witnesses were materialized.

## Verification

Lean candidate, no source admissions. Stacked on the exact certified signed-lattice parent #195. Dedicated workflow checks out the exact PR head, rebuilds the pinned API and parent, runs the new module twice with warnings fatal, and audits eleven new plus twelve parent transitive axiom reports. Do not classify as machine-certified before the successful run.
