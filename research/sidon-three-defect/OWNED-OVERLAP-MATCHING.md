# Finite ownership matching — 2026-12-10

Status: kernel-checked supporting lemmas, not a new Sidon bound.
Parent: PR #57, 791642a0dad4a1f4c23c14151d443f537db1d6ec.
Canonical target: Erdos30.erdos_30 (Svyable/formal-conjectures).
Claim: isolated branch research/sidon-owned-overlap-matching-dec10.

## Spec and selected gap

The current upper-bound campaign needs arithmetic multiscale ownership rigidity:
a forced macroscopic escaped seam ledger, almost-complete short-distance
occupation, and a uniform middle must be incompatible. Capacity-only arguments
and a single-scale marginal do not supply this implication. The proposed floor
2 sqrt(2)/3 is an upper-bound subproblem, not the full two-sided conjecture.

PR #57's overlap_matching_SPEC has an abstract Sidon : Prop that does not encode
sum uniqueness; it is not a valid arithmetic premise by itself. This isolated
file replaces that interface with SumUnique A and explicit membership, left/
middle/right separation, and right marks < N. It preserves the overlapTriples
enumerator verbatim (checked below) but deliberately does not import the admitted
SPEC file. No claim about the original SPEC declaration's axioms is made.

## Certified dependency slice

- mem_overlap: exact enumeration iff membership and x+a+N=y+b.
- row_of_mem and row_order: construct the separated row, prove x<y.
- difference_unique: Sidon sum uniqueness implies forward difference uniqueness.
- overlap_matching / fixed_labels / fixed_owner: seam labels and ordered owner
  pairs determine one another among admissible rows.
- fixed_left_lower, fixed_left_upper, fixed_right_lower, fixed_right_upper:
  for a fixed endpoint label, ownership edges are separately injective in each
  owner coordinate. They form a directed partial matching (paths may share an
  upper vertex with another edge's lower vertex).
- packing_coordinate_unique: x+a determines all four labels, yielding an
  injection into the packing-coordinate intersection. The full list-level
  cardinality bridge requires deduplication or nodup premises.

## Replay

Run from the repository root:

    lean +leanprover/lean4:v4.35.0-rc2 -DwarningAsError=true research/sidon-three-defect/OwnedOverlapMatching.lean

This is an independent prelude-only research file, not a Lake module. The
standalone file is checked with warnings as errors; the upstream statement
repository and its Lake build are unchanged. The first prelude check returned
exit 1 for unused variable huv, repaired by prefixing the binder. Final exit 0.
All 12 printed axiom sets are [propext, Quot.sound]. No new admissions.
The checked file does not depend on the parent file's admitted declarations.

## Remaining gap / handoff

These are exact finite constraints, not a proof of multiscale rigidity. The
missing arithmetic step is a scale-uniform forbidden configuration or lower
bound on forced holes/window variance from ownership, not just separate
coordinate injections. The full conditional implication and its asymptotic
hypotheses remain unproved. No Palomar, upstream PR, merge or solved-status
change. Other concurrent ownership/path burners were observed; this branch
concentrates on the concrete enumerator-to-arithmetic interface, not a claim
of priority over those independent arguments.
