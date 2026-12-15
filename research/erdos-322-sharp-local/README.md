# Sharp local triple-cube collision threshold (Erdős #322 variant)

Exact target: `NovelFreeVariants.sharp_local_cube_threshold` in SharpThreshold.lean.

A collision consists of two different sorted triples of integers in [N,N+H] with equal cube sums (repetitions permitted). Every such collision for N >= 27680 satisfies 32N <= H^3. Conversely, for every positive integer k and every nonnegative integer B there exist N > B, H > 0, and six distinct bases in [N,N+H] forming an equal-cube-sum collision, with k H^3 <= (32k+1)N.

The quantified integer statement expresses sharpness without a real liminf API or a minimum-width existence assumption. It implies the sharp cube-root leading constant under both repeated and distinct conventions. It does not resolve the global multiplicity assertion of Erdős #322.

The six donor modules are byte-identical to PR #122 head ee796fc8f2264f98a464458a985c7b63b20c781d; its [job log](https://github.com/Svyable/unsolved-math-lab/actions/runs/48987976057/job/150675752555) reported standard axioms for their declarations but failed in unrelated modules. This independent draft audits all six modules and the new apex at its own exact head. No prior build status is inherited.

For u=256k+B+1, the existing distinct family has H^3=32N+D(u), D(u)<=4096(u+1)^4, N>=16(u+1)^6. Since (u+1)^2>=256k, kD(u)<=N. This closes the rational sharpness quantifier.

The Chebyshev shape, moment rigidity and Prouhet–Tarry–Escott parametrizations have prior literature. See [PR #122 progress record](https://github.com/Svyable/unsolved-math-lab/blob/ee796fc8f2264f98a464458a985c7b63b20c781d/research/novel-free-variants-20261212/PROGRESS.md). Priority is not established; AI-assisted. No licence, merge or registry submission asserted.

Verification: pinned Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474; warnings fatal; named declaration coverage and standard axioms only. Status remains pending until the exact-head dedicated workflow succeeds.
