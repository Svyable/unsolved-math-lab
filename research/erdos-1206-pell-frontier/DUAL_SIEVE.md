# Unrestricted dual inert-prime sieve

Parent #187 at e0ccef6c8fa8651b3894cd4445cab67e94360246 passed 13 exact declarations with standard axioms. This sibling stack does not inherit verification.

For p>=5 prime, p=2 mod 3, and p not dividing k, B²+12k² cannot vanish mod p: if it did, w=(B−2k)/(4k) would satisfy w²+w+1=0, so w³=1. Since p−1=1 mod 3, Fermat gives w=1, impossible for p>3.

Use BOTH equations from the corrected frame:
aC=6k(B²+12k²),
(a+36k²)(C+6k)=6k(D²+12k²).
Thus p cannot divide a or a+36k² whenever p does not divide k. The exclusion applies to every frame, irrespective of gcd or primitivity.

Exactly p²−2p+2 pairs (k,a) modulo p survive: p choices when k=0 and p−2 for each of p−1 nonzero k. This is the local cardinal theorem.

## Unrestricted count (written)
For a finite set of such primes P, put Q=product P. Chinese remaindering gives exactly product_{p∈P}(p²−2p+2) surviving residue pairs mod Q. In 1<=k<=T, 1<=a<=A the count is at most
(floor(T/Q)+1)(floor(A/Q)+1) product_{p∈P}(p²−2p+2).
Consequently for A=O(T²), the count is o(T³): first choose the fixed P large, then let T→∞. Indeed the product of densities tends to zero by divergence of reciprocal primes 2 mod 3.

Quantitatively, choose p<=y=(log T)/4 for large T. By the prime number theorem (or a Chebyshev bound theta(y)<=2y eventually), Q<=T^(1/2). Mertens in AP gives product_{p<=y,p=2 mod 3}(1−1/p) asymptotic to a positive constant / sqrt(log y). Since
1−2/p+2/p²=(1−1/p)²(1+1/(p−1)²),
the product of densities is O(1/log y). For A=10T² we obtain O(T³/log log T) distinct admissible parameter pairs, uniformly in gcd. Mertens AP reference: K. S. Williams, J. Number Theory 6 (1974), 353–359, DOI 10.1016/0022-314X(74)90032-8.

This is an unrestricted saving in the counting stage, not a power saving. The uniform Pell fiber estimate M^epsilon still precludes claiming a new consecutive-interval exponent or even an endpoint log improvement without a sharper average fiber estimate. The CRT/asymptotic argument is written, not formalized. Local exclusion and residue count are the exact Lean targets; new audit pending. Historical priority not established. AI-assisted.
