# Length-seven correction and same-gap modular cuts

## Scope

This formalizes the classical product/LCM correction already described in
`math-attacks.md` §4 and `prior-art.md`, then adds unconditional exclusions
for infinite families of gaps between two actual length-seven blocks.
The same-gap and carry arguments below go beyond the periodic identity.
The full disjoint length-seven problem remains open in this work. No external
proof code was copied, and no historical-priority claim is made.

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

## Finite certificate connected to the actual block LCM

- `seven_correction_table` verifies the recursive correction at all 60 residues.
- `seven_correction_lookup` extends the table to every natural input using the
  proved period; no unproved surrogate correction is used.
- `seven_finite_ratio_cover`, `seven_finite_ratio_realized`, and
  `seven_ratio_distinct` prove that the increasing ratios are exactly the
  22 listed values. Realizing a correction ratio is not realizing an LCM collision.
- `seven_ratio_pair_valid` proves positivity, increasing order, coprimality,
  and `a*b | 60` for every listed pair.
- `seven_collision_ratio` and `seven_disjoint_collision_ratio` prove
  `a*P_7(m)=b*P_7(n)` for a listed pair from an actual collision.
- The 1,995 cuts, 1,605 survivors, overlapping equality and false shorter
  periods are kernel theorems. Finite checking uses `decide`, not a native oracle.

These are formalizations of the classical reduction, with its existing
mathematical priority preserved. The contribution is the checked connection
from the concrete LCM to the exact finite spectrum.

## New unconditional cuts using the actual gap

Put `d=m-n`. The new `SevenGapObstruction.lean` retains the same gap in both
polynomial inputs: `a*P_7(n+d)=b*P_7(n)`. It proves polynomial congruence
transport for every natural start, then checks finite root-free certificates
with kernel `decide`. Thus there is no upper bound on n, d, or the block values.

The strongest single-prime bridge also keeps the actual correction ratio.
If the two starts agree modulo 4, both primitive coefficients are odd.
Agreement modulo 3 or modulo 5 removes that prime from both coefficients.
This follows from the actual 60-entry correction table, with all 1,605 realized
increasing ratios covered. The small remaining subsets have no roots modulo 17
at the following gap residues:

- If `d % 4 = 0` and `d % 17 ∈ {8,9}`, the LCMs differ.
- If `d % 3 = 0` or `d % 5 = 0`, and `d % 17 ∈ {7,10}`, the LCMs differ.

These are the two branches of `seven_gap_carry17_cut`. In particular,
`seven_gap_mod68_cut` excludes every gap congruent to 8 or 60 modulo 68, and
`seven_gap_eight_cut` proves `M_7(n) != M_7(n+8)` for every natural n,
including n=0. Gap eight gives disjoint seven-term blocks.

Two additional certificates use the full 22-ratio list:

- `seven_gap_mod323_cut` excludes all gaps with residue 26, 145, 178, or 297
  modulo 323. For mod-17 gap residues 8/9, seventeen ratios have no roots.
  The other five are excluded at mod-19 gap residues 7/12.
- `seven_gap_mod7429_cut` excludes gaps congruent to 8 modulo 7429 using
  primes 17, 19, and 23. The third prime excludes ratio 60 after the first two
  leave that ratio for gap eight. This family is not wholly contained in
  the mod-68 family.
- `seven_two_start_mod323_cut` states the first cut directly for any ordered
  actual starts n<m using `(m-n)%323`.

The independent integer replay also verifies that the two carry branches plus
the already-proved positive multiples-of-60 cut describe all 99 gap classes
modulo 1020 excluded by this particular one-prime-17 test. That count is a
replay statistic; no stronger blanket assertion is inferred from it.

Free independent residues for the two polynomial inputs always admit common
zero products at these primes. Keeping the actual gap is therefore essential;
the construction does not contradict the prior raw-congruence/CRT obstruction.

## Exact remaining wall

The 60-by-60 residue table has 1,995 nonincreasing-defect pairs,
which the formal cut excludes, and 1,605 increasing-defect pairs.
The table, both counts, and the following 22 primitive ratios are now
kernel checked in `SevenResidueCertificate.lean`, in addition to the
independent integer replay:

6/5, 5/4, 4/3, 3/2, 5/3, 2, 12/5, 5/2, 3, 10/3, 15/4, 4,
5, 6, 20/3, 15/2, 10, 12, 15, 20, 30, 60.

For each surviving ratio b/a, the remaining arithmetic equation is
`a*P_7(m)=b*P_7(n)`, with the actual residues supplying that correction
ratio and m>=n+7. The new cuts exclude the gap families stated above across all 22 ratios, but
none of the 22 ratio equations is eliminated for every gap. Other disjoint
pairs remain untreated. No integral-point bound or full length-seven theorem
is claimed.

The concrete overlapping equality M_7(27)=M_7(28) is retained as a
positive control: its correction grows from 48 to 60, so the residue
cut correctly does not exclude it. False periods 7 and 30 are rejected.
The mixed-length equalities 210 and 420 are checked as controls, never
treated as equal-length collisions. A new disjoint control uses n=178621 and
d=7: its actual correction ratio is 15/4, and its product equation passes
all three modular tests, but the actual LCMs differ. Passing congruences is
only a necessary condition; it is not evidence of an actual collision.

## Verification

The dedicated workflow checks out the exact PR head, compiles all four core
modules with Lean 4.36.0 and warnings fatal, requires all 38 named
axiom audits to lie in {propext, Classical.choice, Quot.sound}, and runs
the independent integer replay in ordinary and optimized Python modes.

The original period-only revision passed local Lean 4.36.0 with warnings fatal.
The gap/carry extension uses the dedicated remote exact-head workflow as its
compiler gate; certification must be read from the current head's run, never
inherited from the previous period-only revision, PR #92, or a written proof.

Reproduction with Lean 4.36.0 on PATH:

```bash
mkdir -p .build/research/erdos-677
export LEAN_PATH="$PWD/.build"
lean -DwarningAsError=true -o .build/research/erdos-677/BlockLcm.olean research/erdos-677/BlockLcm.lean
lean -DwarningAsError=true -o .build/research/erdos-677/SevenDefect.olean research/erdos-677/SevenDefect.lean > seven-defect-audit.txt
lean -DwarningAsError=true -o .build/research/erdos-677/SevenResidueCertificate.olean research/erdos-677/SevenResidueCertificate.lean >> seven-defect-audit.txt
lean -DwarningAsError=true -o .build/research/erdos-677/SevenGapObstruction.olean research/erdos-677/SevenGapObstruction.lean >> seven-defect-audit.txt
python3 research/erdos-677/audit_seven_defect.py seven-defect-audit.txt
python3 research/erdos-677/check_seven_defect.py
python3 -O research/erdos-677/check_seven_defect.py
python3 research/erdos-677/check_seven_gap.py
python3 -O research/erdos-677/check_seven_gap.py
```
