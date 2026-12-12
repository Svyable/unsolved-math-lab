# Erdős 257 / 153 / 1087 — which exact variant can be full unconditional Lean soonest?

Audit date: 2026-12-11. Labels are exact: **CLAIM** = unrefereed
manuscript claim, **written** = proof text exists and was read/replayed,
**Lean/PURE** = kernel-checked here or in the cited PR, standard axioms.
No novelty or priority is claimed for any of the three; no Palomar or
upstream submission is proposed. The main problems 257, 153, 1087 all
remain open in every case below — each candidate is a variant/partial
bound, and "full unconditional exact variant" means proving that
variant's exact statement end-to-end in Lean with no imported
unformalized theorem.

## Ranking

| rank | variant | status | deepest unformalized input | remaining Lean work |
|---|---|---|---|---|
| 1 | 153 Bendkule `liminf f(n) ≥ 78553515076/2804263935 = 28.0121689…` | CLAIM, written reduction, both rational certificates rebuilt/replayed (partial, not Lean) | none external: sliding-window L² Sidon stability + degree-120 Legendre–Hankel certificate | definitions (Sidon, sumset gaps, `f`), window-stability reduction, reflected exact certificate checker |
| 2 | 257 prime-pair Lambert irrationality, every infinite prime-pair selection, every `b ≥ 2` | CLAIM, written proof audit-clean (PR #88), Lean core PURE for finite kernels | Green–Tao (claimed formalization by Boris — **unverified in this audit**, see below) | moment/sieve lemma, Ramsey/biclique signal construction, CRT assembly, analytic limit; multi-thousand lines even with Green–Tao imported |
| 3 | 1087 Wan `O(n^{17/8}(log n)^{1/8})` isosceles, `O(n^{25/8}(log n)^{1/8})` degenerate | CLAIM, written partial, exponent arithmetic replayed, no specialist review | polynomial partitioning + Lund–Petridis restricted bisector-energy bound, neither in Mathlib | incidence-geometry infrastructure that does not exist in Mathlib, then the whole cell-by-cell argument |

## Why 153 is first

It is the only candidate whose entire dependency closure is elementary
plus a finite exact certificate. The certificate half is already
rebuilt and replayed in exact rational arithmetic (written/computational,
not Lean); ingesting it is a reflected-checker job of the same shape as
the Sidon certificates already done in this portfolio, not new
mathematics. The reduction half is Cauchy–Schwarz window counting —
the finite inequality every sliding-window argument starts from is
already Lean (`window_count_L2`, Hankel PSD form, constant bracket in
the erdos-30 `research/erdos153-bendkule` worktree, unmerged at audit
time). This PR adds the missing elementary interface in front of it:

- `sidon_card_sq_le`: Sidon `A ⊆ [0,D]`, `|A| = n` ⟹ `n² ≤ 2D + n`
  (off-diagonal pairs inject into nonzero differences).
- `gap_sq_sum_baseline`: gaps summing to `2D` over `(n+2)(n-1)/2` gaps
  with `n(n-1) ≤ 2D` ⟹ `∑ gaps² ≥ 2n²(n-1)/(n+2)`, i.e. mean squared
  gap `≥ 4n(n-1)/((n+1)(n+2)) → 4`.

**Correction flagged:** the elementary Cauchy–Schwarz baseline is `4`,
not `16`. The constant `16` already consumes the sharp Sidon diameter
bound `D ≥ (1-o(1))n²`; any write-up calling `16` "the classical
Cauchy–Schwarz constant" is silently importing Erdős–Turán-strength
input. Bendkule's `28.0121689…` must therefore be credited against the
correct baseline, and the formalization must either prove the sharp
diameter bound or route around it via window stability (the written
reduction claims the latter — that is the step to audit hardest).

**Flip lemma (next):** the window-stability decomposition
`Q(A) = c + Q_cert + o(1)` with `Q_cert ≥ 0` instantiated at the
Bendkule constant — i.e. turning the written reduction into one exact
finite inequality per `n` that the certificate checker can close.
Until that exists, 153 is CLAIM/written, not PURE, and the constant
is not a theorem.

## Why 257 is second, and the Boris caveat

The written proof stands as far as the PR #88 audit could check: no
fatal gap, elementary except Green–Tao as a black box, Lean core PURE
for the compression/digit kernels. Two gates remain, in order:

1. **Green–Tao formalization existence is unverified here.** The task
   context asserts a Boris formalization exists; this audit could not
   confirm an importable, exact-statement, toolchain-matching Lean
   Green–Tao. Public leaderboard material is ambiguous (a 2026
   "solved by" line against a statement file that still shows
   `sorry`). Until a repo/commit/statement/axiom audit is pinned,
   257's Lean closure has a hole exactly the size of Green–Tao.
   This PR formalizes only the consumption interface
   (`prime_subprogression`: prescribed indices `j0 + A0·u` in a prime
   progression give primes with step a multiple of `A0`); the
   largeness bookkeeping (step and terms beyond cutoffs) is not here.
2. Even with Green–Tao imported, the moment/sieve lemma, signal
   prescription (biclique/Ramsey dichotomy), CRT assembly and the
   `o(1)` vs `1/16` limit are a multi-thousand-line formalization
   with no existing Mathlib scaffolding for most steps.

Flip condition: pin the Boris Green–Tao (repo, commit, exact
statement, axiom audit, toolchain). If it imports cleanly, 257's
remaining work is long but elementary, and it closes on 153; it does
not pass 153 while the moment lemma is unformalized.

## Why 1087 is third

Wan's exponent improvement (17/8 = 2.125 vs Pach–Tardos/Katz–Tardos
2.135862…, degenerate exponent 25/8) is CLAIM/written-partial:
exponent arithmetic replays exactly (`wan_exponents` in `FlipCore.lean`
pins the numerics), two AI readings found no gap, no specialist has
read it. But the proof's engine — polynomial partitioning plus a
restricted bisector-energy bound applied cell by cell — has no
Mathlib presence at all: no polynomial partitioning, no bisector
energy, minimal incidence geometry. Formalizing the exact variant
means building that infrastructure first, which is a larger project
than 153's whole closure and than 257's post-Green–Tao tail.
The conjectured `n^{3+o(1)}` remains open regardless.

## Verdict

Cook 153 first: pin definitions, formalize the window-stability
decomposition as an exact finite inequality, ingest the degree-120
certificate with a reflected checker. In parallel, one cheap audit
flips 257's ranking input: verify or refute the Boris Green–Tao
formalization. 1087 stays written/CLAIM until incidence infrastructure
exists; its exponent core is pinned here so the arithmetic cannot drift.

Labels summary: 153 CLAIM/written + certificate replay (partial),
Lean interfaces PURE (this PR + erdos-30 worktree core); 257
CLAIM/written audit-clean, Lean core PURE (PR #88), Green–Tao gate
unverified; 1087 CLAIM/written partial, exponent arithmetic PURE
(this PR). Nothing here is submission-ready; nothing claims novelty.
