# Erdős 649: every primitive exponent ray has infinitely many missing primes

**Exact theorem (written unconditional proof; Lean candidate).** For every fixed coprime u,v≥0, infinitely many primes p are never the greatest prime divisor of (2^u 3^v)^m−1 for any positive m. The infinite set of excluded primes may depend on (u,v). This does not interchange the quantifiers in Tong's open reverse question.

## Three square classes

Write X=D s² with s≥1. Coprimality of u,v implies not both even, so D is 2,3, or 6. Use these elementary Aurifeuilian identities, in which T=D z²:

| D | d | C_d(T) | F_±(z) |
|---|---|---|---|
| 2 | 4 | T²+1 | 2z²+1 ± 2z |
| 3 | 6 | T²−T+1 | 3z²+1 ± 3z |
| 6 | 12 | T⁴−T²+1 | 36z⁴+18z²+1 ± (36z³+6z) |

The product of F_- and F_+ is C_d(T), which divides T^d−1. Both factors are positive and strictly increasing on integer z≥1 (expand at z=t+1; every coefficient is nonnegative, linear coefficients strictly positive). Any common prime >3 would divide the difference. For D=2 or 3 this forces z=0 modulo that prime, incompatible with a vanishing factor. For D=6 the difference is 12z(6z²+1); either z=0 or T=−1, both incompatible with C_12(T)=0. Thus the fresh factors below are distinct.

## Fresh-factor lemma

Suppose a|R, 0<a<f, and f≡a (mod R²). Write R=a k and f=a+R²j. Then f=a(1+Rkj). Its second factor is >1 and congruent to 1 mod R. It has a prime divisor outside the entire old divisor supply R. This is the key uniformization; one need not estimate the valuations of old primes.

## Construction

Fix X=D s² and d from the table. Let R=X^d−1 and M=R². Because gcd(X,M)=1, Euler gives X^phi(M)≡1 (mod M). Choose arbitrarily large primes l≡1 (mod 2 phi(M)), using the elementary cyclotomic theorem on arbitrarily large primes congruent to one (Mathlib `Nat.exists_prime_gt_modEq_one`). Put z=s X^((l−1)/2). Then D z²=X^l, z≡s (mod M), and z>s.

Apply the fresh-factor lemma separately to a=F_-(s), f=F_-(z), and a=F_+(s), f=F_+(z), using their divisibility at s and polynomial congruence. Obtain distinct primes p,r outside R. Both divide C_d(X^l), hence X^(dl)−1. Neither is 2 or 3: if such a prime divides X^(dl)−1, X is nonzero there and Fermat gives X^d=1, since d is even, contradicting freshness.

For any prime factor w>3 of C_d(Y), the multiplicative order of Y is exactly d: for d=4 use Y²=−1; for d=6 use Y³=−1 and Y²≠1 (else Y=2 and 3=0); for d=12 apply the d=6 argument to Y², then ord(Y)=12. Therefore ord_w(X^l)=d. The order of X divides dl and is a multiple of d. Since l is prime, it is either d or dl. The first case would make w divide R, impossible. Hence ord_p(X)=ord_r(X)=dl.

Order the two primes p<r. If p divides X^m−1, dl divides m, hence r also divides X^m−1. It follows that P(X^m−1) can never be p. Moreover dl≤p−1 and l is arbitrarily large. This gives infinitude and covers all three square classes. QED.

## Regression actually executed

Independent Python/SymPy: 300 exact identity, gcd, growth, and divisibility controls for D in {2,3,6}, 1≤s≤100; 36 factorization cases for prime l in {5,7,11}, 1≤s≤4, giving 125 exact multiplicative-order checks on fresh primes. Another 1446 checks of the fresh-factor quotient for all 1≤R≤100, every divisor a of R, and j in {1,2,3}. All passed. Illustrative fresh pairs at l=5: X=18, primes 15101 and 145501, order 20; X=12, primes 31 and 421, order 30; X=6, primes 61 and 181, order 60. These examples are not the infinitude proof.

## Scope and prior art

The same-order transfer is classical, as used for base 2 in RMM 2020 problem 6 and discussed in Erdős Problems #649. Aurifeuilian factorizations are classical. The explicit all-ray quantifier and fresh-factor argument were developed independently in this pass. Initial search did not establish historical novelty; no priority is claimed. The forward Tong theorem is known and certified in #177. The unresolved reverse problem requires a single infinite excluded set common to ALL primitive directions. The proof above gives a possibly different set on each ray and cannot be promoted to that common-set claim.

Lean file AllPrimitiveRays.lean contains the exact universal ray statement, the three identities, the fresh-factor bridge, root-order argument and elementary cyclotomic progression step. CI rebuilds the byte-pinned maxPrimeFac API and audits the nine exported proof declarations. No successful new Lean receipt yet.
