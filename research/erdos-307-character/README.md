# Two-factor character obstruction for Erdős 307

AI-assisted research, 12 December 2026. This directory contains a written unconditional variant argument, an exact finite certificate, and independently compiled Lean components. The complete cardinality theorem is not yet a Lean theorem.

## Target and status

Let P,Q be finite sets of natural numbers greater than 1. Require pairwise coprimality inside each set and

    (sum_{p in P} 1/p) * (sum_{q in Q} 1/q) = 1.

The variant fixes |P|=2. The new target is

    |Q| >= 1414, and therefore |P union Q| >= 1416.

This is a lower bound for a restricted variant. It is not a resolution of the prime-set problem or a claim that the coprime variant has no solutions.

| Component | Status |
|---|---|
| Exact list-product/cofactor bridge | Lean proof bodies compiled; exact-head CI rechecks the committed source |
| Explicit 322-row Boolean contradiction in 643 variables | Lean kernel checked |
| Generic bounded repeated-squaring correctness | Lean kernel checked |
| Literal lists/masks shared by Lean and JSON | Python audit compares them exactly |
| Character interpretation of every matrix coefficient | Independently checked by explicit square residues; full Lean alignment remains |
| Reciprocal mass, composite penalty and forced support | Written argument with exact rational checks; not fully transported into Lean |
| Full 1416-total lower bound | Written/computational result candidate; not yet end-to-end Lean certified |
| Priority | Candidate only; targeted search found no duplicate of this stronger bound, not an exhaustive priority guarantee |

The earlier 1414-total bound is already claimed in Bonfioli's work. We do not claim that bound as new. The potential additional contribution is the finite character obstruction ruling out the next even support size.

## Shape first, then vocabulary

A reciprocal identity leaves a small mass deficit. A composite denominator spends too much of that deficit, so the remaining support must consist of primes. Omitting a sufficiently small prime spends too much as well; this forces a common core. After that, the only freedom is choosing optional primes.

Each forced prime reads that choice through one binary sign equation. The certificate selects 322 such equations. Every optional coefficient cancels, while their right-hand sides sum to one. That is the contradiction.

The fingerprint is:

    reciprocal deficit -> composite penalty -> forced prime core
      -> multiplicative sign equations -> finite XOR obstruction.

The donor facts are classical: reduced fractions, least-prime packing, multiplicativity of quadratic characters and Boolean linear algebra. The candidate new mechanism is their exact combination at this support threshold, with a finite certificate. We do not assign new priority to those donor facts.

## First committed arithmetic theorem

For a list A, let D(A) be its product and T(A) its reciprocal numerator:

    D([])=1, D(a::A)=a*D(A)
    T([])=0, T(a::A)=D(A)+a*T(A).

The Lean file proves

    D(L ++ p::R) = p * D(L ++ R)
    T(L ++ p::R) = D(L ++ R) + p * T(L ++ R).

Therefore

    T(L ++ p::R) + 4 = 2*D(L ++ p::R)
      implies p divides D(L ++ R)+4.

For p>=4, and every natural exponent e, it also proves

    D((L ++ R).map(q -> q^e)) mod p = (p-4)^e mod p.

The final declaration is Erdos307.CofactorBridge.cofactor_power_residue.
It requires neither primality, distinctness, internal coprimality, Fermat's
theorem nor a conjecture. Repeated entries are allowed. This is a proved
arithmetic bridge to modular powers; the later finite-support and
character-identification steps must still be supplied.

## First committed finite theorem

Erdos307.SupportParity.certificate_unsat proves

    not exists x : Nat -> Bool,
      every literal certificate row r satisfies Holds 643 x r.

Holds is explicitly the parity dot product of a packed coefficient mask with
the first 643 Boolean entries. The proof combines rows by XOR. Closed kernel
checks prove that the combined coefficient mask is zero and the combined
right-hand side is true. There is no external certificate-validity premise.

The module also checks the 643/1174/322 dimensions and the product of the
forced-prime list. These checks do not, by themselves, identify the literal
matrix with the arithmetic conditions on every hypothetical reciprocal
solution.

## Backwards proof of the proposed bound

### 1. Normalize the two-element factor

Write P={a,b}, 2<=a<b, gcd(a,b)=1, D=product Q and
T=sum_{q in Q} D/q.

Internal coprimality of Q gives gcd(T,D)=1: modulo a prime dividing one
denominator, precisely its cofactor remains nonzero. Also gcd(a+b,ab)=1.
Uniqueness of reduced positive fractions in

    (a+b)/ab * T/D = 1

therefore gives

    D=a+b, T=ab.

Consequently gcd(D,ab)=1 and P,Q are disjoint.

### 2. Force a=2 below the target

Assume k=|Q|<=1413. For k<=3 the reciprocal product is at most

    (5/6)*(1/2+1/3+1/5)=31/36<1.

For k>=4, D>=2*3*5*7=210. If a>=3, then b>=D/2, so

    1/a+1/b <= 1/3+2/210 = 12/35.

Distinct least-prime divisors bound the other reciprocal sum by the sum of
the first k prime reciprocals, which is below 8/3 for k<=1413. The product
is then below (12/35)*(8/3)=32/35. Thus a=2.

Now b=D-2 is odd, all members of Q are odd, and

    sum_{q in Q} 1/q = 2-4/D.

Every cofactor D/q is odd. Since T=2D-4 is even, k is even.

### 3. Reduce to k=1412

Let p_j be the j-th odd prime and S_j=sum_{i<=j}1/p_i. The exact checker
verifies the stated rounded upper sums below.

For k<=5, S_k<1, whereas D>=5 gives 2-4/D>=6/5.
For 6<=k<=1411,

    D>=3*5*7*11*13*17=255255
    S_k<=S_1411<1.99994<2-4/255255.

Thus, among k<=1413, the only remaining possibility is k=1412.

### 4. Exclude every composite denominator

For k internally coprime odd denominators with at least one composite,

    sum 1/q <= S_(k-1)+1/p_k^2.

Proof: order their distinct least prime divisors r_i. Then r_i>=p_i.
A composite with least prime r_j is at least r_j^2. Hence the reciprocal
sum is at most S_k-(1/p_j-1/p_j^2). The loss 1/p-1/p^2 decreases for p>=2,
so its smallest possible value among p_1,...,p_k occurs at p_k.

For k=1412, p_k=11789, and exact rational checking gives

    S_1411 + 1/11789^2 < 2-4/255255.

This contradicts the required reciprocal mass. All 1412 denominators
must therefore be distinct odd primes.

### 5. Force a finite universe and a common core

Set M=10^15. Termwise upward rounding gives the exact integers

    U1411=1999935866426304
    U1412=2000020691263017
    U1413=2000105429844494,

with S_j<=Uj/M and (Uj-j)/M<S_j.

Let D10=3*5*7*11*13*17*19*23*29*31=100280245065 and
tau=2-4/D10. Since D>=D10, the required reciprocal sum is at least tau.

The checker verifies, with exact fractions,

    U1411/M + 1/15593 < tau
    U1413/M - 1/9479 < tau.

If a support prime is at least 15593, the first inequality bounds the
other 1411 terms and contradicts the required mass. Thus every support
prime is at most 15592.

If an odd prime p<=9479 is omitted, the maximal sum of 1412 remaining
prime reciprocals is S_1413-1/p, at most S_1413-1/9479. The second
inequality again contradicts the required mass.

Define

    U = odd primes <=15592       (1817 primes)
    F = odd primes <=9479        (1174 forced primes)
    O = U minus F                (643 optional primes).

Every remaining candidate has Q=F union V, V subset O; it would choose
238 optional primes. The contradiction below excludes every optional
subset, without needing that cardinality.

15593 is the first excluded integer, not a prime (15593=31*503).
No primality claim about that cutoff is used.

### 6. Turn the cofactor congruences into binary equations

For each forced prime p, reduction of T+4=2D modulo p gives

    D/p = -4 mod p.

Let chi_p denote the quadratic character on the nonzero residues mod p.
Because 4 is a square,

    product_{q in Q, q!=p} chi_p(q) = chi_p(-1).

Encode character -1 as bit 1. Move the forced contribution to the right:

    XOR_{q_j in O} bit_p(q_j)*x_j
      = bit_p(-1) XOR XOR_{q in F, q!=p} bit_p(q).

The literal certificate lists 322 forced primes (all at least 5), their
643-bit coefficient masks, and their right-hand sides. XOR of these masks
is 0; XOR of the right-hand sides is 1. Hence no optional subset works.

No rank assertion or search exhaustiveness is needed: the displayed
linear combination is already a complete finite contradiction.

Together, steps 1-6 exclude k<=1413. Since P and Q are disjoint,
|P union Q|=2+k>=1416.

## Independent replay and falsifiers

Run:

    python3 research/erdos-307-character/independent_check.py
    python3 -O research/erdos-307-character/independent_check.py

The independent checker uses trial division and explicit square-residue
sets. It does not reuse the generator's sieve, modular exponentiation or
Gaussian elimination. It checks 585074 character entries, every selected
mask/RHS, the forced product, exact reciprocal bounds, and all finite
dimensions. Normal and optimized Python returned identical results.

Controls:

- Deleting the final selected row fails the XOR contradiction check.
- Flipping a right-hand-side bit fails the contradiction check.
- Perturbing a literal coefficient mask is detected by recomputation.
- Allowing 1 admits P={1,5}, Q={2,3}, with reciprocal product exactly 1.
- Dropping internal coprimality admits P={2,3}, Q={2,3,5,6}.
- The first 1412 odd primes with 11783 replaced by 11801 pass the
  modulo-8 cofactor test but fail the integer identity and 167 selected
  character rows (first failed selected prime: 17). A modulo-8 argument
  alone does not close the case.

Certificate JSON SHA256:
1609ce0895816e757e11c905a38c469c5c2fcaedc0d6cef842d53afdb29b108b.

## Lean build and exact wall

The workflow uses Lean 4.36.0, fatal warnings, the actual PR head SHA,
seven named matrix/helper audits and ten cofactor audits. It allows only
propext, Classical.choice and Quot.sound; it rejects admissions, custom
axioms and native_decide. The Python auditor also binds all Lean literal
data to the independently replayed JSON data. Check the Actions result at
the exact reported head before calling that head green.

The remaining formal wall is explicit:

1. Transport arbitrary internally coprime reciprocal sets to D=a+b,T=ab.
2. Formalize least-prime packing, the composite penalty and the finite
   mass cutoffs, proving the forced/optional support inclusion.
3. Identify every literal coefficient with its modular-power sign inside
   Lean and compose the generic product-sign bridge with cofactor_power_residue.
4. Conclude the cardinality theorem in the original finite-set language.

The clone inherits the plan, never the proof status. The current compiled
components do not silently discharge any of these transport obligations.

The next mathematical wall beyond this target is different: at support
size 1414, S_1413 already exceeds 2. The single-largest-prime estimate no
longer supplies a finite universe. Extending this proof requires a new
mass or correlation restriction, not a larger repeat of the same cutoff.

## Prior art, scope and licensing

- [Erdős problem 307](https://www.erdosproblems.com/307).
- [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/307.lean).
- Bonfioli's [paper at commit e4857f688ce3f4db739bf3cb45d231fe1cf07b51](https://github.com/ElVec1o/erdos307/blob/e4857f688ce3f4db739bf3cb45d231fe1cf07b51/paper/erdos307.tex) already claims the 1414-total two-factor bound, including the internally coprime extension. Its two-element identity is prior work; this directory independently derives the arithmetic and audits the exact finite slack.
- Grau, Oller-Marcén and Sadornil, [On mu-Sondow numbers](https://arxiv.org/abs/2111.14211), provides the classical congruence vocabulary. Here the relevant relation is specifically sum_{p|D}1/p+4/D=2. It is not a statement about every 4-Sondow number.
- The prior paper's stated license is CC BY 4.0 and its code is MIT.
  This directory copies neither source code nor proof text from it.
  The lists and certificate are independently generated arithmetic data.
  Do not infer a repository-wide license from this attribution.

Targeted primary-source and exact-statement searches found the old
1414-total result and no duplicate of this particular 1416-total
certificate. Absence from that scan is not a proof of novelty.

## Next cook prompt

Finish only the exact finite-support bridge first. Pin the current
CharacterCertificate and CofactorBridge blobs, define Q=F union V with
V subset O, and prove that T(Q)+4=2D(Q) forces every selected character
row. Use multiplicativity of modular powers; no prime-distribution
hypothesis is needed. Preserve the independent square-residue checker.
Require fatal-warning Lean exit 0, named standard-axiom audits, exact-head
CI, and the mod-8 near-miss falsifier. Then separately transport the
least-prime/composite mass argument to arbitrary internally coprime sets.
Do not label the full bound kernel-certified until those bridges close.
