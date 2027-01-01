# unsolved-math-lab

A research repo for attacking unsolved problems with agents, proofs, experiments, and public-facing mathematical exposition.

## Mission

This repository is built to:
- track unsolved problems and partial progress
- coordinate human + agent mathematical work
- separate conjectures, heuristics, computations, and formal proofs
- turn raw work into polished papers, notes, and interactive content

## Initial focus

- Erdős Problem #460
- Related additive, multiplicative, and coprimality problems
- Companion expository and research content in the style of the target site

## Repository map

- `docs/problems/` problem briefs and canonical statements
- `research/` working notes, attacks, proof sketches, references, and logs
- `formalization/lean/` Lean experiments and proof artifacts
- `content/` structured source material for polished articles and apps
- `site/` future website/app for publishing polished mathematical content

## Workflow

1. Pick a problem.
2. Create a problem brief in `docs/problems/`.
3. Maintain a live research log in `research/<problem-id>/`.
4. Record conjectures, failed paths, computational evidence, and proof fragments.
5. Promote mature results into `content/` and the publishing site.

## Verified research results

- [Kovalev’s Hardy matrix inequality in dimension three](research/hardy-matrix-upper/DIMENSION-3.md): proved with an exact continuous certificate; in any dimension a counterexample needs rank at least four on both sides. [Replay instructions](research/hardy-matrix-upper/README.md#repeat-the-proof-check).

## Research standards

- Distinguish proved statements from heuristics.
- Tag every claim with status: `open`, `conjecture`, `lemma`, `proved`, `failed`, or `needs-check`.
- Link every note back to a source, thread, paper, or computation.
- Preserve dead ends when they teach structure.

## Initial tasks

- connect GitHub and publish this repo
- add the full statement of Erdős #460 from primary sources
- collect forum discussion and existing formalization details
- add a problem template for future problems
- build the first polished problem page in `site/`

## Naming

Suggested GitHub repo names:
- `unsolved-math-lab`
- `svyable-math-lab`
- `frontier-math-agents`
- `erdos-problem-lab`

## License

Original work in this repository is licensed under the [Apache License, Version 2.0](LICENSE). Third-party material, and folders with their own LICENSE file, keep their own terms. See [THIRD_PARTY.md](THIRD_PARTY.md).
