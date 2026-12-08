# Sun A255916 — universality of (5; 3, 57)

Status: OPEN; finite computation reproduced 2026-12-07 (America/Chicago). Written reductions below, not independently reviewed or Lean checked. No priority or novelty claim.

## Exact target
For all n ≥ 0, find z ∈ ℤ and x,y ∈ ℕ such that
n = z(3z−1)/2 + x(x+1)/2 + y(55y−53)/2.
The pair (3,57) is absent from Sun's listed pentagonal pairs; universality would refute the only-if direction of conjecture_3, not prove it. A counterexample to this candidate alone would not settle Sun's classification.

Sources:
- [OEIS A255916](https://oeis.org/A255916)
- [Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/255916.lean), blob 06313a004d2dd5d9116c486dfa2162fb35987e99.
- [Upstream issue #9678](https://github.com/google-deepmind/formal-conjectures/issues/9678) reports the (3,57) lead and finite search; credit its author LautaroPetaccio for the reported lead.

## Exact quadratic reduction (written elementary identity)
Set u=6z−1, v=2x+1, w=110y−53. Then
55u² + 165v² + 3w² = 1320n+8647,
with u ≡ −1 (mod 6), v odd and ≥ 1, w ≡ −53 (mod 110) and ≥ −53. Conversely these restrictions recover the indices exactly. Dropping the w sign constraint is not justified by squaring.

## Eisenstein norm reduction (written argument; classical input)
Fix y≥0, let r=n−y(55y−53)/2 and M=6r+1. Require r≥0. Then
4M=(6z−1)²+3(2x+1)².
The norm a²−ab+b² in ℤ[ω], ω³=1, ω≠1, equals ((2a−b)²+3b²)/4.
The classical norm criterion for M>0 is that every prime p≡2 mod 3 occurs to even exponent. For the converse here M≡1 mod 6. Modulo 2, a,b cannot both be even; multiply by a unit (which cycles the three nonzero residue pairs) to make b odd. Then u=2a−b is odd, and u²≡4M≡1 mod 3, so u≡±1 mod 6. Choose the sign of u to obtain −1 mod 6, and replace b by |b|. This yields z∈ℤ and x≥0 without changing the squared expression. Thus the exact remaining problem is to find y≥0 with M=6n+1−165y²+159y>0 satisfying the inert-prime criterion.

## Failure of any uniform finite index bound (written CRT argument)
For each y=0,...,B select a distinct prime p_y≡2 mod 3 with p_y>3. Put c_y=1−165y²+159y. Impose 6n+c_y ≡ p_y (mod p_y²). Since 6 is invertible modulo each modulus, CRT gives an infinite arithmetic progression of n; choose n large enough that all M_y>0. Every such M_y has valuation exactly one at its assigned inert prime and cannot be a norm. There are infinitely many such primes (classical Dirichlet, or elementary proof for residue 2 mod 3). Hence no fixed B suffices. This does not disprove unbounded universality.

## Finite experiment
Run: python verify.py (NumPy).
Replayed in the current session. The boolean table includes all generalized pentagonal + triangular sums ≤20,000,000; the index ranges provably cover all nonnegative terms within the bound. For each y in increasing order, subtract its polygonal term and check the table. Remaining counts:

| max y | remaining |
|---:|---:|
|0|11071290|
|1|5912819|
|2|3057782|
|5|417056|
|10|16493|
|20|22|
|25|1|
|29|1|
|30|0|

Final output: last (30, 1, [3906663]) exceptions 0.
20,000,001 integers covered including zero. This is not a proof of the infinite statement, nor a Lean certificate.

## Next gates
- Review published universality results for ternary quadratic polynomials and cosets; preserve the one-sided index.
- Check local representability and possible spinor exceptions. A local criterion alone is insufficient.
- Seek an unconditional construction or a counterexample; record failed approaches.
- Independently audit any proof and replay it in Lean before any Palomar or upstream solved-status submission. Keep the existing upstream conjecture unchanged.
