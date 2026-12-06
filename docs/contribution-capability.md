# Contribution capability: internal integration preflight

The aim is accepted, reproducible mathematical contributions per unit of
research effort, not PR volume. This is an internal tool; do not open upstream
PRs or change mathematical status based on its output.

## Existing components

- [unsolved-math](https://github.com/Svyable/unsolved-math): evidence-first queue,
  claims, sealed packets and independent verification.
- [ProofBot](https://github.com/Svyable/proofbot): source-mapped forward and
  reverse proof review; not kernel verification.
- This lab: isolated experiments, reusable tooling and mathematical regressions.
- Problem repositories: pinned Lean toolchains, exact statements, proof
  development, explicit theorem/axiom audit and independent replay.
- Upstream destinations: Formal Conjectures, Mathlib, Palomar, or the problem
  database, only for appropriate scopes and with attribution/authorization.

## Run the preflight

With an already authenticated, appropriately scoped GitHub CLI:

```json
[
  {"repo": "Svyable/example", "pr": 5, "required_checks": ["CI/verify", "audit"]}
]
```

Save as a local JSON manifest. Replace the example with actual PRs and exact
check labels (workflow/job for CheckRun, context for StatusContext). Run:

```sh
python tools/contribution_readiness.py targets.json
python -m unittest discover -s tests -p 'test_contribution_readiness.py'
```

The checker reads PR metadata and check rollups twice around a comparison of
exact base and head commit IDs. It reports blockers for drafts, closed PRs,
conflicts, unknown/blocked merge states, stale bases, missing/ambiguous/failed
checks and changed refs. Empty check lists cannot pass. It does not merge,
write comments, install software or modify repositories. Exit 0 means all
targets passed this limited preflight; exit 1 means a blocker or observation
failure; exit 2 means an invalid manifest. A single target or batch up to 100
can be checked, serially, using the caller's existing GitHub authorization.

**Limits:** a check name alone does not establish that a new Lean file or the
right theorem was tested. GitHub's observations are not an atomic transaction.
Recheck exact refs, branch rules, actual workflow coverage and submission
requirements before any integration. PREFLIGHT_PASS is not merge authorization,
an independent mathematical review or a proof of novelty. The checker is
intentionally conservative about skipped/neutral checks and stale branches.
No live benchmark or throughput gain is claimed.

## Scale in this order

1. Freeze target statement, source revision, definitions, license and attribution;
   check current upstream issues and PRs for overlap. Assign one bounded
   obligation to one branch, including expected tests and stopping condition.
2. Use existing research queue and ProofBot for independent problem decomposition,
   counterexamples and proof obligations. Keep independent verification inputs
   distinct from the author context.
3. Use isolated, pinned Lean environments and cache by toolchain/dependency
   revision. Compile new files explicitly; audit named declarations; compare
   exact upstream statements and definitions. Preserve proof assumptions and
   record unresolved obligations, not just green statuses.
4. Run the read-only preflight for integration triage. Refuse stale or uncovered
   work; preserve prior art, negative results, and honest scope. Do not permit
   bypassing branch protections or external submission rules.
5. Benchmark a fixed internal pilot against the current single-agent workflow.
   Track accepted/replayed obligations per agent-hour, CI minutes, duplicate
   work, false-pass rate, post-review defects, and reviewer burden. Compare
   single-agent, bounded independent lanes, and more complex orchestration only
   with matched budgets and identical task sets. Scale the simplest winning
   architecture; no public submissions are part of this pilot.

First pilot inputs: existing 1115 supersession and the 1168 #5 / 514 #24/#25
repair cases. They illustrate scope, stale base, missing module headers and
missing target coverage, not newly established mathematical results. The tool
is a first integration guard, not a replacement for the research contract.
