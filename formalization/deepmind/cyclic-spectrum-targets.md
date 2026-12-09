# Frozen candidate targets for Palomar and Formal Papers

2026-12-06. Operator-directed AI-assisted research. This is a statement-to-source
specification, not Lean code, an external submission, or a completed formal proof.
It is designed to avoid an unnecessary real-analysis dependency in the first
research-level formalization. Exact mathematical source:
[CV-15 direct construction](https://github.com/Svyable/unsolved-math/issues/29#issuecomment-7465605448)
and [forbidden-window extremum](https://github.com/Svyable/unsolved-math/issues/29#issuecomment-7465612983).
The older manuscript draft 0.1 has the same topological goal but a longer proof.
No priority established. Independent review pending.

## Definitions to audit before writing Challenge

- k positive; F_k = FreeGroup(Fin k), generators c_j.
- For n>=2, let sigma_(n,i): F_k -> FreeGroup(Fin n) send c_j to
  a_((i+j) mod n). Use explicit modular indices, not a totalized zero-degree
  convention. Define pi_(k,t) = sigma_(t,0).
- Cyclic group C(W,n) = PresentedGroup of the set of n relators
  a_i * sigma_(n,i+1)(W) * inverse(sigma_(n,i)(W)), for i in Fin n.
  The canonical generator images must be specified; no surrogate group
  consisting only of finite representations.
- Admissible S is a finite subset of integers >=2 containing 2, closed
  under divisors >=2. S is the exact spectrum only among degrees n>=2.
- K_Q(C) is the set of distinct subgroups ker f for SURJECTIVE homomorphisms
  f:C->Q. Hom_Q(C) is the set of all homomorphisms. Both are finite for a
  finitely generated C and finite Q: restriction to the n distinguished
  generators is injective. Do not silently use Nat.card on an unproved
  infinite type. A5 is the alternating group on Fin 5, order 60, not S5.
- W lies in the derived subgroup of F_k; retain the stronger actual
  periodic-kernel property pi_(k,t)(W)=1 for each t in S.

## CP-1: primary integer-arithmetic realization statement (candidate)

For each admissible S and every pair of natural numbers a,b with
0 < a < b, there exist k>=1, W in F_k', N>=2 such that:

1. for every t in S, pi_(k,t)(W)=1;
2. for every n>=2, C(W,n) is trivial (Subsingleton underlying type) iff n in S;
3. for every n>=N, b * d(C(W,n)) >= a * n, and
   (|K_A5(C(W,n))|)^b >= 60^(a*n).

Prefer to prove (1), (2), and the cardinality inequality first, then derive
the generator-number inequality from the finite Hom bound. This is the
integer form of CV-15: choose long-marker parameters r,T with free-entry
fraction 1-(r+4)/(r+4+Tr)-2/r >= a/b. Each free entry has 60 possibilities;
the based assignment map is injective and kernels are distinct. If F_n is
the actual number of free entries, b*F_n >= a*n and |K| >= 60^F_n. Raising
to b gives the stated integral-power inequality. No log or real-exponent
axioms are needed. The integer target retains the same rational
approximation content as the near-maximal growth claim (all a/b<1);
it does not assert exact rank equality, individual group infinitude,
or topology. Formal proofs of finite counts and actual instances remain.

Candidate names (not existing declarations):
CyclicCoverSpectrum.exact_finite_realization_with_independent_quotients
CyclicCoverSpectrum.rank_lower_bound_of_kernel_count

## CP-2: primary finite forbidden-block bound (candidate)

For every k>=1, W in F_k, every finite group Q of cardinal q>1, and every
n>=2,
  |Hom_Q(C(W,n))|
  <= (q^(k+1) - q + 1)^(n/(k+1)) * q^(n%(k+1)).
Every nonidentity constant window of length k+1 violates the corresponding
cyclic relation. Restrict to disjoint complete blocks, count all possible
assignments ignoring additional relations, multiply by the remainder.
This finite inequality is the exact quantitative precursor of the entropy
upper bound. Derive strict normalized limsup <1 separately; together with
CP-1 (fixed A5) obtain supremum 1, never attained, for representation growth.
Do not derive upper bounds on d(C) from this upper bound on Hom counts.

Candidate name: CyclicCoverSpectrum.hom_count_forbidden_block_bound.

## CP-3: geometric interpretation (separate, not in first Challenge)

Given W in F_k', substitute a_j=x^j(yx^-1)x^-j into W, with F(x,y).
The one-fusion ribbon presentation <x,y : y w=w x>, the meridional filling
and kernel description identify its branched group with C(W,n). Credit
Kanenobu–Sumi DOI 10.18910/77230 §2 and Kanenobu–Marumoto DOI
10.18910/7001 §6 Prop.6; Alexander module zero from the commutator condition,
duality/UCT homology proof, nontrivial degree excludes unknot, rank upper
bound n-1. These geometric facts are source-based dependencies, not proven
in the algebraic Challenge. Do not introduce them as custom Lean axioms.
If a separate formal theorem is conditional, state all hypotheses visibly.

## Existing Mathlib API and reduction

- [FreeGroup.Basic](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/FreeGroup/Basic.html):
  FreeGroup.of, FreeGroup.lift, lift on generators; use standard free group.
- [PresentedGroup](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/PresentedGroup.html):
  normal-closure relation and homomorphism lift; the theorem
  PresentedGroup.closure_rels_subset_ker is relevant to quotient factorization.
- [GroupTheory.Presentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Presentation.html):
  Group.Presentation.ofFreeGroupHom_rel and presentation infrastructure.
- [Generators](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Generators.html):
  generating family via Subgroup.closure of range, not a bespoke group rank.
- Mathlib.GroupTheory.SpecificGroups.Alternating.Simple is a candidate source
  for simplicity of alternating groups; check exact pinned theorem and
  cardinality APIs before committing imports. No claim that port has built.
- Use standard Group, MonoidHom, normal Subgroup, commutator subgroup and
  finite card APIs. Existing core Ops/Hom/Word proofs are an independently
  checked model of the algebra, not a replacement for Mathlib. Prove adapters
  or reuse the standard lemmas. Compare exact types; no fake API placeholders.

## Dependency and source mapping

| Proposed target | Source | Existing checked bridge | Remaining proof obligation |
|---|---|---|---|
| CP-1 direct interpolation | CV-15 §§1–2 | periodic_word_interpolate | Standard FreeGroup, generator evaluations, derived subgroup and periodic maps |
| CP-1 small degrees | CV-15 §3 | periodic_kernel_witness, equal-kernel target iso | alternating groups, conjugacy/order/generation, exact periods, distinct kernels |
| CP-1 long markers | CV-15 §4 | marker_orbit_rigid, marker_breaks_short_period, reconstructed_relator | block language/window coverage, explicit A5 generators, finite parameter counts |
| CP-1 trivial degrees | CV-15 §1 | vanishing_reindex_kills_generator | PresentedGroup universal property, generators and triviality iff |
| CP-2 | CV-15 companion | constant_window_forbidden | finite product count, then limsup analysis |
| CP-3 | CV-15 §1, manuscript §1 | none for topology | geometric and homological identification |

Verified supporting snapshot 2205f507718720fe1d6627d3a12c671cfab1ccdb:
[local Comparator audit](https://github.com/Svyable/unsolved-math/issues/29#issuecomment-7468333786).
Six compared conditional declarations only. Lean/NanoDa/con-ron all accepted.
No formal proof of CP-1, CP-2 or CP-3 yet.

## Release mapping

Palomar: CP-1 and CP-2 are the proposed substantive Challenge; CP-3 separately
if it becomes fully verified. Require a small self-contained statement
module using allowlisted imports, exact matching Solution, public immutable
licensed repo, supported pins, all module headers, schema-valid metadata,
Comparator and independent kernels, nonvacuity review, rights and human
authorization. No registration from the private pilot.

Formal Papers: after an identifiable reviewed release with confirmed licence,
choose formal-papers-2026/other/<approved-slug> (or actual arXiv ID route).
Use official new_work.py and doctor preflight/check-pr; exact current PaperLib
pin, source section and theorem mappings above, scoped build, axiom audit,
no raw manuscript sources, CLA and author/rights attestation by human. No
invented identifier. Formal Conjectures is distinct: possible source-linked
open research questions on infinite spectra or actual rank attainment only
after literature and duplicate review, not the solved/claimed CP-2 statement.
No external submission made.

Reference policies verified 2026-12-06:
https://palomar-registry.org/how-to-submit
https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md
https://github.com/google-deepmind/formal-conjectures/blob/main/STATEMENTS.md
