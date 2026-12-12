# Erdos 708: bundled gcd collision repair

## Status and exact contract

**The local Lean build passed** for the exact source in commit
58b75a7039f9a76ad1492e3e8b8c97340e6072a0, with warnings treated as errors.
All six named axiom receipts pass the allowlist
{propext, Classical.choice, Quot.sound}; there are no additional proof axioms.
The source escape guard and all 13 audit-gate test cases also pass.

The build used Lean 4.33.1 on macOS arm64 and mathlib commit
0df444a360eaa60ab8c11dca51a86af692955474. The Linux execution host was unstable,
so the local check used an isolated directory with the same pinned dependency.
The GitHub Actions job is a separate check and remains pending at the time of
this receipt. No successful GitHub run is claimed.

Exact source SHA-256:
6db66841108811cc84d184dbe12e9dd81faffe3b3b39bd4e53f2d26c1356dfe4.

See [the compiler log](verification/local-lean.log) and
[the source-and-axiom manifest](verification/local-manifest.json).

The source's main declaration is:

**THEOREM** `Erdos708.prod_dvd_of_bundled_repairs`.

Let \(A,B\) be finite sets of positive integers. Assume each prime divides at
most two members of \(A\). Assign each \(a\in A\) an anchor \(f(a)\in B\) divisible
by \(a\). For every distinct noncoprime pair \(a,a'\) with \(f(a)=f(a')\), require
some \(r\in B\) such that

\[
r\ne f(a), \qquad \gcd(a,a')\mid r.
\]

Then \(\prod_{a\in A}a\mid\prod_{b\in B}b\).

The repair points may coincide with one another and with unrelated anchors.
The statement does not assume the desired product divisibility, a valuation
cover, an injective assignment, or a global matching.

**FALSIFIER** if the prime multiplicity hypothesis is dropped:
\(A=\{2,4,8\}\), all anchors \(8\), all three pair repairs \(4\), \(B=\{4,8\}\).
Every required gcd divides \(4\), but \(64\nmid32\). The finite arithmetic is
recorded as `rank_three_deduplication_falsifier`.

**FALSIFIER** if a repair may equal its own anchor:
\(A=\{2,4\}\), anchor and repair \(4\), \(B=\{4\}\), and \(8\nmid4\).
The finite arithmetic is `own_anchor_falsifier`.

**EXACT WALL**: the interval witness construction and the cardinality bound for
the union of anchor and repair images are Lean-checked declarations in
`exists_interval_cover_bundled`. The graph cycle-rank corollary below remains
a written argument, not a declaration in this file. No resolution of the
unrestricted \(g(n)\le2n\) question is claimed. Novelty beyond the identified
prior art is not established.

## Why deduplication is safe

Fix a demanded prime \(p\). It divides zero, one, or two members of \(A\).

With one member, its anchor supplies the full required exponent. With two
members \(a,a'\), write \(u=v_p(a)\) and \(v=v_p(a')\). If their anchors are
distinct, the two selected anchors supply at least \(u+v\). If they coincide,
that anchor supplies at least \(\max(u,v)\). The repair is a different selected
integer and supplies at least \(\min(u,v)\), since it is divisible by the gcd.
Thus their combined supply is at least \(u+v\).

For this particular \(p\), no third input creates further demand. A repair's
coincidence with a point used for another prime changes none of these
inequalities. This explains precisely why requiring every repair to be
globally new is unnecessary, and why the three-input falsifier matters.

## Interval consequence (Lean checked)

Let \(A\subseteq\{2,\ldots,M\}\) be nonempty with distinct inputs and with
every prime in at most two inputs. Let \(I=\{x+1,\ldots,x+M\}\), \(x\ge0\).
For each \(a\), choose any divisible anchor \(f(a)\in I\); such an anchor exists
because \(a\le M\).

Let \(G\) be the simple graph on \(A\) in which \(a,a'\) are adjacent exactly
when \(\gcd(a,a')>1\). Let \(E_f\) consist of the edges whose anchors coincide.

For distinct \(a,a'\le M\), \(d=\gcd(a,a')\le M/2\): otherwise both positive
multiples of \(d\) below \(M\) would have to equal \(d\). The two consecutive
multiples
\[
d(\lfloor x/d\rfloor+1),\qquad d(\lfloor x/d\rfloor+2)
\]
lie in \(I\). At least one differs from \(f(a)\). Choose it as the repair for
that edge. The union \(B\) of the anchor image and all repair points therefore
satisfies
\[
\prod A\mid\prod B,\qquad |B|\le |f(A)|+|E_f|.
\]

The written argument is valid for arbitrary initial anchor choices. The
Lean theorem `exists_interval_cover_bundled` chooses the first
multiple of each input after x, constructs the repair function by finite
choice, and builds B as a union of finite images. Its explicit conclusion is
product divisibility and the displayed cardinality bound. Deduplication can
only decrease that bound.

## Cycle budget (written proof)

Write the nonempty fibers of \(f\) as \(C_1,\ldots,C_h\). The collided edges
are exactly the edges internal to the induced subgraphs \(G[C_i]\).
For each fiber, write \(c_i\) for its number of connected components and
\(\beta_i\) for its cycle rank. Then
\[
h+|E_f|
=h+\sum_i(|C_i|-c_i+\beta_i)
=n+h-\sum_i c_i+\sum_i\beta_i
\le n+\beta(G).
\]
Here each \(c_i\ge1\), and the disjoint union of the induced fiber graphs is
a subgraph of \(G\), so its cycle rank \(\sum_i\beta_i\) is at most \(\beta(G)\).
Consequently \(|B|\le n+\beta(G)\).

If the gcd graph is a forest, then \(\beta(G)=0\), and \(|B|\le n\). In this
case the at-most-two-inputs-per-prime assumption follows automatically:
three inputs divisible by one prime would form a triangle.

## Duplicate audit and license boundary

Chen's existing written collision-cycle theorem proves an \(n+\beta\) bound
for the **bipartite input-prime incidence graph** without the prime multiplicity
restriction. Its source is
[sec_remains.tex at dc150fd723184cc4e6f367aac6e7a8c9c7890f34](https://github.com/chy4pro/erdos-708-explicit-upper-bounds/blob/dc150fd723184cc4e6f367aac6e7a8c9c7890f34/paper/sec_remains.tex).
That section explicitly says its results are not formalized.

For multiplicity at most two, contracting the shared-prime vertices produces
a multigraph with one edge per shared prime. The simple gcd graph merges
parallel prime edges. The written consequence here can therefore be a
strictly smaller numerical bound: for \(A=\{6,12\}\), the incidence graph has
cycle rank one, while the simple gcd graph is a tree with cycle rank zero.
This observation distinguishes the formulas; it is not a priority claim.

The Lean proof was written independently and copies no external proof code.
It uses mathlib's standard factorization API. Chen's README reports CC0 for
that repository; no reliance on that license is needed for copied code here.

## Build and trust

Pinned dependencies:

- Lean: `leanprover/lean4:v4.33.1`.
- mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- source baseline: `Svyable/unsolved-math-lab` at
  `08e1023caf56e657e2186db0e979c67dd6842f20`.

The workflow checks out the exact PR head, fetches only the needed mathlib
import cache, compiles this file with warnings treated as errors, and requires
exactly the six named axiom receipts. It rejects every axiom outside the
standard allowlist and guards the source against proof escapes. The guard has
four positive and nine rejection tests. The workflow uploads the exact source,
compiler log, and a manifest with the Git SHA and source/log SHA-256 hashes. The finite falsifiers are proved with
kernel computation (`decide`), not native evaluation.

To reproduce from the pinned mathlib checkout:

```sh
lake exe cache get Mathlib/Data/Nat/Factorization/Basic.lean Mathlib/Algebra/Order/BigOperators/Group/Finset.lean Mathlib/Order/Interval/Finset/Nat.lean
lake env lean /path/to/CollisionCover.lean
```
