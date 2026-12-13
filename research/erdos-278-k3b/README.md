# Two-color matchings on K_{3,b}

## Scope and status

This is the independently written Lean counting and optimization core for the two-layer Erdős #278 variant. It counts the matchings of an arbitrary Boolean coloring directly. It does not assume an abstract sequence of pair/triple counts.

**Initial upload status:** a written proof and uncompiled Lean candidate, preserved during the workspace outage of December 12, 2026. The local compiler session was interrupted before returning a result. No local success is claimed for that upload. Promotion of any declaration requires the dedicated workflow to succeed at the exact commit under review, with all nine named axiom reports accepted. The workflow also invokes the separate kernel checker. CI results for older commits do not certify a newer source.

The cylinder-coverage and arithmetic-density theorems remain separate transport tasks. No Palomar registration or general Erdős #278 resolution is claimed. Mathematical priority of the scoped optimization has not been established.

## Definitions

The three rows are distinguished. Their colors are functions f,g,h : Nat -> Bool; only values at column indices 0 <= j < b are used.

- pairCount b f g counts pairs (i,j) with i != j and f(i)=g(j).
- monoPairs is pairCount(f,g)+pairCount(f,h)+pairCount(g,h).
- monoTriples counts triples (i,j,k) with distinct columns and f(i)=g(j)=h(k).

Every two-edge matching has a unique increasing pair of row indices. Every three-edge matching has a unique tuple in row order. Hence these definitions count unordered edge matchings once; there is no extra factor of two or six.

## Main statements and written proofs

Write m2=monoPairs, m3=monoTriples.

### Exact double count

For every b, including b=0,1,2 with natural truncated subtraction,

    (b-2)m2 = b(b-1)(b-2) + 2m3.

Count incidences (P,T), where T is a three-edge matching and P a monochromatic two-edge submatching. A fixed P extends in exactly b-2 ways. There are b(b-1)(b-2) triples T. A two-color triple has three monochromatic pairs when all colors agree and one otherwise. This gives the identity.

The Lean proof derives this from the eight Boolean triples, finite-sum interchange, and explicit exclusion of two occupied columns. It does not enumerate graph colorings or assume the incidence formula.

### Pair lower bound

For b>=3,

    m2 >= b(b-1).

The multiplier b-2 is positive and the extra term 2m3 is nonnegative. The lower bound fails for b=2: color the two column stars differently, and every monochromatic matching has size at most one.

### Weighted defect

For natural b,d,t, if b>=3 and t(b-2)<=2d, then

    b(b-1)d + t m3 <= d m2.

Let e=m2-b(b-1), nonnegative by the pair lower bound. The identity gives (b-2)e=2m3. Multiplying the coefficient condition by e gives 2t m3<=2de, so t m3<=de. Add b(b-1)d.

This is the sign control needed to turn the count into a coverage bound.

### Uniform matching polynomial

For d>0 the common denominator d^3 turns the polynomial

    3b/d - m2/d^2 + m3/d^3

into the integer numerator

    3bd^2 - d m2 + m3.

Under b>=3 and b-2<=2d, this numerator is at most

    3bd^2 - b(b-1)d.

This follows from the weighted defect with t=1. The coloring that puts one complete row in one color and two rows in the other has m3=0 and m2=b(b-1), so the bound is attained. The file proves both the universal numerator bound and this equality witness.

In the uniform cylinder model, d=d_L*d_R and q=1/d. The capacity hypotheses d_L>=b and d_R>=3 imply d>=3b, which supplies the needed sign condition. Dividing the numerator by d^3 gives the candidate optimum 3bq-b(b-1)q^2. The Lean source here does not formalize that division, the probability model, or the refinement needed for arbitrary labels.

## Bridge obligations

| Step | In this source? | Exact remaining obligation |
| --- | --- | --- |
| Arbitrary Boolean edge coloring -> canonical pair and triple counts | Yes, explicit definitions | Independently review the row-order interpretation |
| Exact matching identity and weighted defect | Lean candidates, gated by exact-head CI | Compiler and named axiom audit |
| Uniform matching-polynomial bound and row-split attainment | Lean candidates, gated by exact-head CI | Compiler and named axiom audit |
| Arbitrary cylinder labels -> endpoint-proper labels without losing union measure | No | Formalize conditional-fiber refinement under full coordinate capacities |
| Proper labels -> inclusion-exclusion over matchings | No | Prove incident cylinders are disjoint and matching intersections have product mass |
| Uniform polynomial -> exact finite-product optimum | No | Combine the last two bridges, positive-denominator algebra, and proper-label existence |
| Unequal-prime density deficit | No | CRT, periodic density, weighted intersection bounds, and coefficient transfer |

For the unequal-prime written argument, the weighted lemma is used with t=16 and d=D^2. Its coefficient condition follows from D>=b>=3 and D^2>=8(b-2), the latter because b^2-8(b-2)=(b-4)^2. After dividing by 16D^6, this yields m2/(16D^4)-m3/D^6>=b(b-1)/(16D^4). It is the combinatorial inequality behind the final parity-averaged correction b(b-1)/(32D^4). Those divisions and the geometric/CRT interpretation are not formalized here.

The clone inherits the proof plan. The table records exactly which hypotheses and statements still need to cross.

## Negative controls

The source contains kernel-reduction candidates for two boundary tests:

1. Two column stars with different colors give m2=m3=0 at b=2 and disprove the positive pair bound there.
2. A three-color rainbow triple has zero monochromatic pairs and disproves the binary triangle identity beyond two colors.

No native evaluation oracle is used. These controls are small proof terms checked by ordinary reduction.

## Verification

Pinned toolchain: leanprover/lean4:v4.33.1. Only the Lean standard library is imported.

From this directory:

    lean -DwarningAsError=true -o K3bMatching.olean K3bMatching.lean | tee audit.log
    python3 audit_axioms.py audit.log
    LEAN_PATH="$PWD" leanchecker K3bMatching

The first command should be used with shell pipefail, as the workflow does. The audit requires reports for all nine named declarations and permits only propext, Classical.choice and Quot.sound. It also rejects proof placeholders and native evaluation tactics in the source. The dedicated workflow checks the pull request's head SHA, not a synthetic merge.

## Attribution and priority boundary

The target and complete written coverage argument were recorded in the user's December 12, 2026 note, *K3b-two-layer-theorem.md*. This source is an independent implementation of its elementary double-counting mechanism.

Relevant prior mechanisms include [StanfordLeanClub's endpoint refinement and matching-polynomial framework](https://github.com/StanfordLeanClub/erdos-problems/blob/08fc6786e3c0ac6667756df24ce6158bf03e3d67/problems/278/paper/current/erdos278_paper.md), [Michael Schroeder's signed independence-polynomial and local-saturation framework](https://michaelschroeder.ai/research/Erdos278/erdos-278-publication-v1.pdf), and [Stijn Cambie's work on Erdős #278](https://arxiv.org/abs/2508.18270).

Refinement, CRT, inclusion-exclusion, and generic matching-polynomial representations are donors. No source implementation from those projects was copied. A global novelty or reuse-license clearance for those external implementations is not asserted or needed for this independently written core.
