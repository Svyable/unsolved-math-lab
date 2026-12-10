# Certified owner-path rigidity

2026-12-10. Definition-first follow-up to COMPARABLE-SCALE-OWNERSHIP.md. Scope: finite abstract integer Sidon structures and seam-owner paths; no asymptotic contradiction or improved coefficient.

## Definitions and bridge

A Frame consists of a positive-difference Sidon predicate on integers and ordered left, bulk and right subpredicates. An Edge is the unique-owner witness with physical labels a in left, b in right, x<y in bulk, satisfying y-x=N+a-b. This is the same equation as the seam translation-packing intersection x+a=y+b-N. No cyclic Sidon or matched-modulus hypothesis.

A typed Path is a nonempty directed sequence of such edges, recording its two bulk carrier endpoints in its type. Its additive voltage is the sum of N+a-b over its edges. The Lean theorem Path.span proves the exact telescoping equality voltage=y-x. Path.positive and Path.endpoints_bulk verify the hypotheses for positive-difference uniqueness. The general theorem path_voltage_rigid proves that arbitrary two paths of equal voltage must have identical carrier endpoints, even with unequal numbers of edges. This does not imply identical intermediate vertices.

The rectangle obstruction is stronger for the special two-edge pattern: suppose endpoint labels (a,b),(c,d) occur consecutively along one directed path and (a,d),(c,b) consecutively along another. The two total voltages agree, so both starts and both finishes agree. But the first edges share a left endpoint label at the same source; Sidon uniqueness forces their right labels equal, contradicting b!=d. If the second path is in the other order, apply the shared-right-label rigidity and a!=c. Thus a full nondegenerate endpoint-label rectangle cannot support both diagonal two-edge paths in any order. These are forbidden configurations of actual owner paths, not a claim that a rectangle of isolated edges is forbidden.

## Verification

Source: OwnershipPaths.lean. Initial six declarations at bbb4166c4fd58b5e36b5c3d33a770f74ac0389aa checked with Lean 4.35.0 (compiler eb6cafb7290e8bd5f2937522d8d804f58f02bafc) on an isolated temporary directory on the connected Mac, exit 0; also pinned Linux Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6) CI run https://github.com/Svyable/unsolved-math-lab/actions/runs/48602404485, job 149352198184, exit 0. Full logs inspected. Arbitrary-path extension 62a0172ea6c0f1be69e9e1999746f84e041f9a9e independently checked with Lean 4.35.0 exit 0, all ten named declarations audited: two with no axioms (equal_span_endpoints, Path.endpoints_bulk), all others [propext, Quot.sound]. No Mathlib, sorry, or nonstandard axioms. Extended CI audit at 4297737599056b7e89030d287d1a5c8dc5871196.

Reproduce:
    elan run leanprover/lean4:v4.33.1 lean research/sidon-three-defect/OwnershipPaths.lean

## Next lemma

The abstract sparse-matching barrier in COMPARABLE-SCALE-OWNERSHIP.md survives the path obstruction: a graph of disjoint edges has no two-edge paths. Thus this exact rigidity is a bridge, not an exclusion of every carrier graph. To leverage it, derive from near-complete short-distance occupation or translation-packing arithmetic a lower bound on composable paths or another additive relation that necessarily triggers rigidity. Alternatively use the exact voltage to formalize incompatibilities with endpoint-internal distances: any positive path voltage in the endpoint-internal difference set would duplicate a distance. This gives a direct higher-order bridge between the endpoint ledger and the bulk owner graph, which does not rely on a rectangle. No conjecture-level result promoted.
