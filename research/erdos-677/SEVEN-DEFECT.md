# Length-seven periodic correction: formal bridge

## Scope

This formalizes a classical product/LCM correction already described in
`math-attacks.md` §4 and `prior-art.md`. It is proof infrastructure for the
length-seven question, not a new solution, a new ratio exclusion, or a
Palomar-ready result. No external proof code was copied.

Write `M_k(n)=lcm(n+1,...,n+k)` and `P_k(n)=product(n+1,...,n+k)`.
The new file defines the correction recursively by
`D_0(n)=1` and
`D_{k+1}(n)=D_k(n)*gcd(M_k(n),n+k+1)`.

## Exact theorems

- `product_eq_lcm_mul_correction`: for every natural k and n,
  `P_k(n)=M_k(n)*D_k(n)`.
- `correction_period`: if each positive d<k divides Q, then
  `D_k(n+Q)=D_k(n)` for every n. The proof distributes gcd over lcm
  and reduces each pairwise gcd to its within-block difference.
- `correction_seven_mod`: `D_7(n)=D_7(n%60)`, including n=0.
- `seven_residue_cut`: if n<m and
  `D_7(m%60)<=D_7(n%60)`, then `M_7(n) != M_7(m)`.
- `seven_aligned_cut`: n<m and n=m modulo 60 imply unequal LCMs.

The order hypothesis n<m is weaker than the target's disjointness
m>=n+7. The correction inequality is an additional explicit hypothesis.
This is not unconditional exclusion of every ordered pair.

## Exact remaining wall

The 60-by-60 residue table has 1,995 nonincreasing-defect pairs,
which the formal cut excludes, and 1,605 increasing-defect pairs.
These counts and the following 22 primitive ratios are independently
replayed in Python; the finite counts themselves are not Lean declarations:

6/5, 5/4, 4/3, 3/2, 5/3, 2, 12/5, 5/2, 3, 10/3, 15/4, 4,
5, 6, 20/3, 15/2, 10, 12, 15, 20, 30, 60.

For each surviving ratio b/a, the remaining arithmetic equation is
`a*P_7(m)=b*P_7(n)`, with the actual residues supplying that correction
ratio and m>=n+7. The period proof does not solve any of these 22
Diophantine tails. A finite no-hit does not establish an integral-point bound.

The concrete overlapping equality M_7(27)=M_7(28) is retained as a
positive control: its correction grows from 48 to 60, so the residue
cut correctly does not exclude it. False periods 7 and 30 are rejected.
The mixed-length equalities 210 and 420 are checked as controls, never
treated as equal-length collisions.

## Verification

The dedicated workflow checks out the exact PR head, compiles both core
modules with Lean 4.36.0 and warnings fatal, requires all seven named
axiom audits to lie in {propext, Classical.choice, Quot.sound}, and runs
the independent integer replay in ordinary and optimized Python modes.

After the workspace recovered, the exact source passed local Lean 4.36.0
with warnings fatal, exit 0, all seven named audits restricted to the
standard axioms, and the independent replay in both Python modes.
Remote CI is a separate exact-head gate. No certification is inherited
from PR #92 or from the written proof.

Reproduction with Lean 4.36.0 on PATH:

```bash
mkdir -p .build/research/erdos-677
export LEAN_PATH="$PWD/.build"
lean -DwarningAsError=true -o .build/research/erdos-677/BlockLcm.olean research/erdos-677/BlockLcm.lean
lean -DwarningAsError=true research/erdos-677/SevenDefect.lean > seven-defect-audit.txt
python3 research/erdos-677/audit_seven_defect.py seven-defect-audit.txt
python3 research/erdos-677/check_seven_defect.py
python3 -O research/erdos-677/check_seven_defect.py
```
