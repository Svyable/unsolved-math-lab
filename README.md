# Unsolved Math Lab

Research on open mathematical problems, with each claim tied to a Lean proof, an exact computation or a written argument that you can check. Failed routes are kept when they explain why a problem is hard.

**None of the named open problems below is claimed as solved.** Each entry says exactly what was proved and how it was checked.

## Start here

| Result | How it is checked |
| --- | --- |
| **Hardy norms of matrices.** A proof package for the upper inequality in [Kovalev's conjecture (6.6)](https://arxiv.org/html/2607.17373v1#S6), for real matrices in every dimension `n ≥ 3`. [Proof map](research/hardy-matrix-upper/UNIFIED-CONCENTRATION.md) | Written argument plus exact integer certificates. Several components are in Lean; the full proof is not, and it has not been externally reviewed. |
| **Pólya's eigenvalue inequality.** The first nonzero Neumann eigenvalue of a disk with an off-center circular hole satisfies Pólya's bound strictly. [Details](research/polya-transverse-sobolev/) | Lean: [`actualFirstEigenvalue`](formalization/lean/PolyaSobolevEigenvalue.lean) · [CI](https://github.com/Svyable/unsolved-math-lab/actions/runs/52206908444) |
| **Equal sums of three cubes in short intervals.** Two different triples in `[N, N+H]` with equal cube sums force `H³ ≥ 32N` once `N ≥ 27680`, and the constant 32 cannot be improved. A local variant of Erdős 322. [Details](research/erdos-322-sharp-local/) | Lean: [`sharp_local_cube_threshold`](research/erdos-322-sharp-local/SharpThreshold.lean) · [CI](https://github.com/Svyable/unsolved-math-lab/actions/runs/49177173356) |
| **Matching numbers to multiples.** In any open window of length `4N`, up to nineteen distinct numbers, each at most `N`, can be assigned distinct multiples. A variant of Erdős 650. [Details](research/erdos-650-weighted-multicut/) | Lean: [`fScale_four_nineteen`](research/erdos-650-weighted-multicut/FourNineteen.lean) · [CI](https://github.com/Svyable/unsolved-math-lab/actions/runs/48988303506) |

Mathematical priority has not been established for these results. The linked pages give prior work, hypotheses and limits. CI links go to the branch runs that checked each proof.

## Check one in a few minutes

The Hardy certificates need only [Node.js](https://nodejs.org/) 18 or later, with nothing to install:

```bash
git clone https://github.com/Svyable/unsolved-math-lab
cd unsolved-math-lab
node research/hardy-matrix-upper/unified-concentration.mjs   # seconds: every n ≥ 21, large top share
node research/hardy-matrix-upper/replay.mjs                  # about two minutes: the other certificates
```

A nonzero `maxFail` or `fail` would mean a certificate did not hold. Lean results pin their own toolchains; each folder gives its replay command.

## Find your way around

- [`research/`](research/): one folder per question, with scope, proof, evidence and dead ends.
- [`formalization/lean/`](formalization/lean/): shared Lean proofs.
- [`docs/problems/`](docs/problems/): problem statements and sources.
- [`ROADMAP.md`](ROADMAP.md): the original project plan.

Related repositories: [500](https://github.com/Svyable/500), [erdos-30](https://github.com/Svyable/erdos-30), [erdos-460](https://github.com/Svyable/erdos-460) and [erdos-650](https://github.com/Svyable/erdos-650).

## How to read a claim

Pages label claims as `open`, `conjecture`, `lemma`, `proved`, `failed` or `needs-check`. A Lean proof shows that the stated theorem follows. It does not show that the theorem is new, or that it answers the original question. Some files, such as [`ForcedWindowFunctional.lean`](research/sidon-three-defect/ForcedWindowFunctional.lean), are specifications with intentional `sorry`s and say so at the top.

## Contribute

The most useful contribution is a specific one: a gap in an argument, a missing citation, a counterexample or an independent replay. [Open an issue](https://github.com/Svyable/unsolved-math-lab/issues/new) with the file and line. [AGENTS.md](AGENTS.md) covers the working rules for AI-assisted contributions.

Research here is AI-assisted and directed by [Sven Hardy Benson](https://github.com/Svyable).

## License

Original work in this repository is licensed under the [Apache License, Version 2.0](LICENSE). Third-party material, and folders with their own LICENSE file, keep their own terms. See [THIRD_PARTY.md](THIRD_PARTY.md).
