# Erdős 677: length seven — period-60 and the modular wall

Status: all three modules passed an exact-source local Lean 4.36.0 replay: exit 0 with warningAsError and 22 named standard-axiom reports. Dedicated exact-head GitHub CI remains queued. No new length-seven collision exclusion is claimed.

Write P(n)=∏_{i=1}^7(n+i), L(n)=lcm(n+1,...,n+7), n≥0. For each prime p the p-adic valuation of P/L is the sum over k≥1 of (number of multiples of p^k in the block minus its indicator of being positive). A prime power >6 contributes zero. Thus, with c_d(n)=floor((n+7)/d)-floor(n/d),

D(n)=P(n)/L(n)=2^(c_2+c_4-2) 3^(c_3-1) 5^(c_5-1).

All counts repeat modulo 60; the 12 possible defects and 22 ratios >1 are in SevenPeriod60.lean. These reproduce the published length-seven reduction, not a novelty claim. For m≥n+7 equality of LCMs requires D(m)/D(n)=P(m)/P(n)>1.

## Exact LCM transport (local replay passed; exact-head CI pending)

SevenLcmBridge.lean imports Lean core only. It defines the actual interval product and recursive Nat.lcm, with a divisibility specification for the entire interval.

The proof proceeds without assuming the prime-power formula:

1. GCD distributes over LCM, proved from core coprime decompositions.
2. Appending n+k+1 to the LCM introduces the exact correction gcd(L(n,k),n+k+1). Induction gives P(n,k)=C(n,k)L(n,k).
3. For 1<=i<j<=7, the distance j-i divides 60. Euclidean invariance gives gcd(n+60+i,n+60+j)=gcd(n+i,n+j).
4. Distributing GCD over the previous LCM proves that C(n,7) has period 60.
5. Kernel evaluation on Fin 60 identifies C(n,7) with D(n). Periodicity then transports the identity to every natural n.

Named endpoint: product_eq_defect_mul_lcm, with the exact collision equivalence collision_iff and the semantic twelve-value certificate defect_mem_values. Controls include n=0 (P=5040, L=420, D=12), failure of period 30, and failure of cloning the length-seven correction to length eight.

All three modules were re-fetched at bb059f37db5a369dd2ddb23496a44d462d71359d, checked byte-for-byte against their Git blob SHAs, and compiled locally with Lean 4.36.0 and warningAsError. Every process returned exit 0. All 22 named axiom reports contain only propext, Classical.choice, and Quot.sound; the principal product identity and collision equivalence use only propext and Quot.sound. The finite period comparison and three controls are axiom-free. The [local replay receipt](audit/local-replay-2026-12-12.json) records the compiler version, source hashes, commands, exit codes, and complete named axiom output.

SevenCollisionRatios.lean is isolated from that checked bridge. It adds monotonicity of the actual interval product, strict growth of the defect at any collision, exclusion when defects agree, and disjoint_collision_ratio. That final declaration takes m>=n+7 and an actual LCM equality and returns a member (a,b) of the listed 22 ratios with both a D(m)=b D(n) and a P(m)=b P(n). The extension passed the same exact-source replay after the shared environment recovered. The stronger endpoint disjoint_collision_ratio uses only propext, Classical.choice, and Quot.sound.

The workflow checks the PR head explicitly with Lean 4.36.0, warningAsError, no unproved placeholders or native computation shortcuts, and 22 named standard-axiom reports across all three modules. A local pass is not represented as an exact-head GitHub pass.

The locally checked bridge closes the specification gap between the correction expression and actual LCMs, and the checked ratio transfer applies the finite list to actual disjoint interval collisions. Neither result eliminates any of the twenty-two nontrivial ratio classes.

## Exact remaining arithmetic target

Put X=n+4, Y=m+4 and F(X)=X(X^2-1)(X^2-4)(X^2-9)=X^7-14X^5+49X^3-36X. For each listed coprime pair (a,b), a disjoint collision requires

    a F(Y) = b F(X),  X>=4,  Y>=X+7,

with the same period-60 residues enforcing a D(m)=b D(n). The unresolved step is to exclude those admissible integer points for every one of the 22 pairs. The current work certifies the reduction to that problem; it supplies no new bound on X.

## Why ordinary modular pruning fails (written proof)

For every r,s modulo 60 and every positive integer M, there exist arbitrarily large n≡r (mod 60), m≡s (mod 60) with m≥n+7 and both P(n),P(m) divisible by M. For each prime power p^e || M, gcd(p^e,60) is at most 5 (one of 1,2,3,4,5). Choose i∈{1,...,7} with r+i≡0 modulo that gcd, then impose n≡-i modulo p^e. This is compatible with n≡r mod 60. Generalized CRT combines the constraints; repeat for s and m. Add multiples of lcm(M,60) independently to make both positive and ensure disjoint blocks.

Consequently the congruence D(n) P(m) ≡ D(m) P(n) (mod M) always has solutions in *every* residue pair, including each of the 22 ratio classes. This is true for any finite collection of moduli combined into one modulus. It does not establish a global integer collision, nor rule out stronger arithmetic constraints (e.g. primitive/unit reductions or approximation bounds).

Next flip: control normalized p-adic units or rational approximations to (D(m)/D(n))^(1/7) with the correct nonzero error and uniform exponent. Avoid counting trivial modular zero roots as progress.

Reference: Thomas Julsgaard, [Erdős's least common multiple problem for block lengths five and six](https://aixiv.online/abs/2612.03214), aiXiv, submitted 9 December 2026, with [author repository](https://github.com/T-Julsgaard/Erdos677). This is an outside, not yet peer-reviewed claim for lengths five/six and a length-seven finite cutoff. The author README explicitly distinguishes Lean-checked reductions from externally verified curve arithmetic. It identifies an effective irrationality bound for (b/a)^(2/7) with exponent below 14/5 as a remaining input for the 22 length-seven ratios.

Provenance correction: the earlier version called this arXiv:2612.03214. That arXiv identifier is an unrelated differential-geometry paper; the intended platform is aiXiv. Author code is MIT and paper/data CC BY 4.0, according to the repository. The Lean files in this PR were derived independently and contain no copied author code. No outside code copied. Local independent exact arithmetic enumeration recovered the ratio list. The exact LCM transport and ratio transfer both have a local compiler receipt; exact-head GitHub CI is pending. The generalized CRT obstruction remains a written proof.
