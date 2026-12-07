# CP-2 finite representation count

This is a staged private Palomar project for the actual finite Hom bound, not
a registered submission. Source: [CP-2 specification](https://github.com/Svyable/unsolved-math/issues/29#issuecomment-7468380043),
[CV-15 extremal argument](https://github.com/Svyable/unsolved-math/issues/29#issuecomment-7465612983),
[refinement and global telescoping](https://github.com/Svyable/unsolved-math/issues/29#issuecomment-7468621525).

The Challenge uses standard Mathlib FreeGroup, PresentedGroup, MonoidHom and
Nat.card. Degree n is positive, and k may be zero. Solution proves the finite
bound using injection into generator assignments and counts of complete blocks
excluding nonidentity constants. No Alexander or simplicity assumption.
The Challenge has one deliberate theorem hole and no proof-bearing import of
Solution. Solution contains no deliberate holes. Actual CI status must be read
at the exact snapshot; the first build caught indexing/equality transport errors.

Toolchain: Lean 4.35.0-rc2; pinned mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.
Run `lake exe cache get`, `lake build`, `lake env lean Solution.lean`, and
`bash verify-comparator.sh` (requires bundled kernels and bubblewrap).
Separate the ordinary build, axiom audit and Comparator outcomes.

The sharper n-1 finite bound and rank upper bound have a deductive proof,
four core-checked telescoping/uniqueness declarations and finite controls,
but are NOT the advertised Challenge theorem yet.
`python -m pytest -q -s test_refined_count.py`: 1 passed in 1.62s, 35 complete
S3 word/degree configurations. Executed SHA-256:
908d6476b5f817df1e843c89c99a8320dc4aa5a7ce4445f8c8f62627f5bf1847;
Git blob 9ada7638b769196eb3f9836ea4d9f7154e91afd8. Same-author tests only.

This CP-2 finite bound is a supporting result in the larger exact-spectrum
project. It may not satisfy Palomar's research-interest gate on its own.
No independent review or novelty claim. The full CP-1, asymptotic corollary,
geometric interpretation, public licensed snapshot, complete metadata and
human approval remain outstanding. No external submission or acceptance.
