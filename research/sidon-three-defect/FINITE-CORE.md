# Sidon finite ownership core

**Status: finite formal lemmas.** This library does not establish a new upper bound for Erdős #30, exclude saturation, or prove the missing asymptotic rigidity lemma.

The three source modules are extracted without mathematical changes from the independently checked research branch, source commit [c202c813](https://github.com/Svyable/unsolved-math-lab/commit/c202c813edb0aef61ba52432d49b7301569efae8). The larger exploratory PR #38 is not part of this contribution.

| Module | Scope | Named declarations |
|---|---|---:|
| CollisionLift.lean | Missing and repeated multiplicity charges, weighted conservation, localization | 12 |
| OwnershipPaths.lean | Integer Sidon predicates, seam paths, voltage rigidity, forbidden rectangles | 10 |
| OwnerBudget.lean | Complete/sound physical owner tables, equivalence of zero budget and Sidon under explicit hypotheses, collision certificates, aggregate distinct-bin charge | 14 |

The exact interface `zero_budget_iff_sidon` requires complete and sound owner lists, no duplicated owner entries, covered physical distances and positive weights. The aggregate inequality requires a certificate for each selected bin; distinct-bin interpretation additionally requires a duplicate-free support. It does not infer collision abundance from near-saturation.

## Reproduce

Install Lean 4.33.1 with elan, then from this directory:

```sh
export LEAN_PATH="$PWD"
for module in CollisionLift OwnershipPaths OwnerBudget; do
  elan run leanprover/lean4:v4.33.1 lean -DwarningAsError=true -o "$module.olean" "$module.lean"
done
```

The dedicated [CI workflow](../../.github/workflows/sidon-finite-core.yml) checks all three modules, requires all 36 named transitive axiom reports, and allows only propext, Classical.choice and Quot.sound. Warnings are errors. The sources have no admitted proof placeholders.

Prior research-branch receipts: [collision lift](https://github.com/Svyable/unsolved-math-lab/actions/runs/48703137163), [physical owner budget with both dependencies](https://github.com/Svyable/unsolved-math-lab/actions/runs/48704605534). The promotion itself must pass its own exact-head build and ordinary repository CI before merge.

## Open boundary

Prove that any near-saturating integer Sidon profile forces incompatible ownership or an independent positive defect. Then use inverse completeness to obtain a uniform positive coefficient gap. Neither implication is included in this finite core.
