# Physical owner budget: exact finite bridge

2026-12-10 Chicago. Connects CollisionLift.lean to OwnershipPaths.lean. No new upper bound on Erdős #30.

## Object and specification
Owner is an integer pair; its span is second coordinate minus first. The multiplicity of a distance counts occurrences in an owner list, not the existence of a selected owner. Complete(A,os) requires every increasing pair of marks to occur. Sound(A,os) forbids fabricated or non-increasing pairs. Nodup prevents duplicate records of the same pair. Covers(A,ds) requires every positive physical distance in the distance support. With positive weights on that support the following equivalence is exact:

    budget os ds w = 0 ↔ SidonOwnerPaths.Sidon A

The forward direction needs completeness, coverage and positive weights. The reverse direction needs soundness and no duplicated records. These are actual hypotheses, not assumed properties of a relaxed profile.

## Higher-order conflict to positive charge
rectangle_collision takes the four affine seam equations for two complementary length-two paths, with increasing bulk marks, right endpoint labels distinct and appropriate order separation. It does NOT assume Sidon. If their total endpoints differ, their equal spans produce a physical collision. If their endpoints agree, the right-label difference equals an internal carrier difference, producing a distinct owner pair. The conclusion is a collision at the common total span or one of the two signed right-label differences; only a positive difference can satisfy CollisionAt. collision_floor translates any such collision to a lower bound by the minimum bin weight when the complete physical table and coverage are supplied.

## Aggregate interface
selected_conflict_budget: a Boolean selection of bins, with an actual CollisionAt certificate for every selected bin in ds, has total selected weight at most weightedExcess. If ds is nodup this charges distinct distances exactly once. Several rectangles producing the same collision bin may not be counted multiple times. No disjointness of the underlying mark pairs is needed for distinct-bin charging.

This is the quantitative bridge from the forbidden-configuration work to the collision-lift energy. It is not yet a proof of a positive asymptotic gap: the remaining structural lemma must force a lower bound on the distinct weighted collision bins (or another incompatible defect) for every near-saturating realization, rather than merely exhibiting many overlapping configurations. For genuine Sidon tables, every certified collision is already impossible; the purpose of this interface is to rule out relaxed candidate realizations quantitatively. Matching-like owner graphs may contain no such rectangles, so the existing matching obstruction is not removed.

## Reproduce
The dedicated workflow sidon-owner-budget.yml builds both imported modules with Lean 4.33.1, then checks OwnerBudget.lean and audits the 14 named theorems. Initial build 48704325535 failed on Nat.le.trans field syntax and implicitly used hypothesis lints. Repaired source 2de5b2676a38035076d5d1d0665e56f769ed6964, audit workflow 3c8796507dd4d825602a33a62d17c91ded543129, run 48704487424. The separate collision-lift build 48703137163 passed all twelve audits. No changes to Collatz.

## Final certification
Source commit c202c813edb0aef61ba52432d49b7301569efae8: removed two redundant simp arguments reported by run 48704487424 (all fourteen declarations had already emitted clean axiom reports, but the warning-as-error build failed). Dedicated run https://github.com/Svyable/unsolved-math-lab/actions/runs/48704605534, job 149712482317: compiled both imports and OwnerBudget.lean successfully; all fourteen named declarations audited. multiplicity_zero uses propext only; all other thirteen use propext and Quot.sound only. No sorryAx or nonstandard axioms. Repository CI run 48704605745 also passed. The finite bridge is certified; the asymptotic obstruction is still open.
