# Cyclic-spectrum supporting proofs — Palomar migration pilot

**Not a submission.** A self-contained Challenge and separate Solution port six
previously kernel-accepted conditional lemmas to the minimum supported Palomar
toolchain (v4.35.0-rc2, as inspected 2026-12-06). The substantive exact-spectrum,
near-maximal rank and fixed-target entropy theorems are NOT formalized here.
The supporting lemmas alone may not meet Palomar's mathematical-interest gate.

Original proof snapshot: [020cba1](https://github.com/Svyable/unsolved-math-lab/commit/020cba1cddc23a8f6d4ee129a1062152d6939f6c),
source blob 72e6889c66d5db8516ac37d0f2d17ecb1f948456; [prior Lean 4.19.0 audit](https://github.com/Svyable/unsolved-math/issues/29#issuecomment-7466218581).
Only six declarations selected for this pilot; their exact types and necessary
definitions are copied independently into Challenge. Solution is a module-header
port of the pinned source, not an import of Challenge. Generation, simplicity,
normality, orbit and recognition are explicit hypotheses. No full free-group
instance, cyclic group presentation, rank, counting or topology proof.

Run from this directory using the pinned toolchain:
  lake build
  bash verify-comparator.sh

The build intentionally warns about the six Challenge theorem holes. Solution
must contain no admissions. Comparator's separate kernel comparison is not
equivalent to an ordinary Lean build; record actual outcomes and logs.
The script uses the bundled verification tools and bubblewrap, following the
current [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate).
No external submission or registry entry has been requested.

## Release blockers

- Final mathematical statement in standard Mathlib groups/free groups and
  finite cyclic presentations; actual instances, counting and nonvacuity.
- Independent review and priority audit; full headline theorem proof.
- Root snapshot must be public, licensed, and all Lean source files must use
  the module system; this private lab still contains legacy Lean files.
- Confirm actual authors/maintainers, license and authority to submit;
  formalization.draft.yaml is deliberately not a final metadata file.
- Build and compare exact release snapshot with current supported toolchain.
- DeepMind: canonical reviewed release, source rights, current PaperLib pin
  and doctor preflight/check-pr. Do not submit supporting classical lemmas
  as new research conjectures. No CLA or submission performed on behalf of
  the operator.
