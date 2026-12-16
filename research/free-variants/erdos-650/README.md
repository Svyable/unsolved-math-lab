# Erdős Problem 650 — Erdős–Selfridge variant

**Label: classical formalization (independent proof of the classical
upper bound) — not novel mathematics, not the exact formula, not
conditional, not a reduction.**

For `A ⊆ {1,…,N}` with `|A| = m`, let `f(m)` be the largest `r` such
that every interval in `[1,∞)` of length `2N` contains `r` distinct
integers, each divisible by a distinct element of `A`. This package
proves, in Lean 4 / Mathlib `v4.35.0-rc2`:

| Theorem | Statement | Source |
|---|---|---|
| `Erdos650.erdos_650.variants.erdos_selfridge` | `f (m^2) ≤ 2m` for all `m` (incl. `m = 0, 1`) | Erdős–Selfridge [Er78]/[Er86c] |

Not claimed:

- `erdos_650.parts.i` (`f m = min m ⌈2√m⌉₊`, van Doorn–Li–Tang
  [VLT26], arXiv:2603.28636) — the exact formula is stronger; this
  package proves only the classical square-case upper bound, directly,
  without the lower bound.
- `erdos_650.variants.erdos_suranyi` (`√m ≤ f m`) — already registered
  as PALOMAR-2026-12-04-000087 (per the 2026-12-11 registry scan in
  the tasking context, the only Palomar entry for problem 650; the
  Selfridge variant is unregistered there).

## Provenance, license, definition match

- Definition `f` and the theorem statement are copied verbatim from
  google-deepmind/formal-conjectures
  `FormalConjectures/ErdosProblems/650.lean` (main
  `9c07ad104a66d835e6318480010d5c17f940adec`, fetched 2026-12-11;
  Apache-2.0), where `erdos_650.variants.erdos_selfridge` is a `sorry`
  with no `formal_proof` link, while `parts.i` links to
  Woett/Lean-files `ErdosProblem650.lean` (Wouter van Doorn's Lean
  formalization of the exact formula, obtained with Aristotle;
  1116 lines, `erdos_f_eq`).
- Woett/Lean-files carries **no license file** (GitHub license API
  404, checked 2026-12-11), so **no code from it is copied here**. The
  proof below is an independent formalization of the classical
  upper-bound construction (the `α_{i,j} = M + i + jD` grid used for
  the upper bound in [VLT26]); attribution is to Erdős–Selfridge for
  the result and van Doorn–Li–Tang for the construction's modern form.
- Definition match: the formal-conjectures `f` (`A ⊆ {1,…,N}`, interval
  length `2N`, offset `x ≥ 1`, natural `b`) differs from the
  Woett `erdos_f` (positive `A`, length `2·max A`, arbitrary real
  offset, integer `b`). This package proves the formal-conjectures
  statement **directly**; no `f = erdos_f` bridge is needed or claimed.
  The counterexample set below has `max A = N` and offset `≥ 1`, so it
  is a valid formal-conjectures instance on its face.

## Proof sketch

`m = 0, 1`: from `f n ≤ n` (distinct `a i` in an `n`-element set).

`m ≥ 2`: put `D = (m^2)!`. Choose `M > 2m + 2mD` avoiding finitely
many bad residue classes: for every prime `p > m^2` dividing some
`q + rD` with `0 < |q| < m`, `|r| < m` (at most `m^2` forbidden
classes mod `p`, so a good class exists; CRT over the finitely many
bad primes), `p ∤ M + i + jD` for all `1 ≤ i, j ≤ m`.

The `m^2` numbers `α_{i,j} = M + i + jD` (`1 ≤ i, j ≤ m`, distinct
since `D > m`) satisfy `gcd(α_{i,j}, α_{k,l}) ∣ i − k`:

- prime `p > m^2` dividing both divides `(i−k) + (j−l)D`, so `p` is
  bad and the choice of `M` excludes it;
- prime `p ≤ m^2`: `p ∣ D` and `(i−k)^2 ∣ D`, hence
  `v_p(D) > v_p(i−k)`, so `p^{v_p(i−k)+1}` cannot divide both.

Generalized CRT gives `x₀` with `α_{i,j} ∣ x₀ − i` for all `i, j`
(shifted so `x₀ − M ≥ 1`). In `(x₀ − M, x₀ − M + 2N)`,
`N = M + m + mD = max A`, a multiple `b` of `α_{i,j}` satisfies
`α_{i,j} ∣ b − (x₀ − i)` with `−α_{i,j} < b − (x₀ − i) < 2α_{i,j}`,
so `b = x₀ − i` or `b = x₀ + M + jD`: at most `2m` distinct values,
hence `f(m^2) ≤ 2m`.

## Verify

```bash
cd research/free-variants/erdos-650
lake exe cache get
lake build            # builds Erdos650Selfridge.lean, prints axiom audit
python3 -O controls.py
```

`Erdos650Selfridge.lean` ends with
`#print axioms Erdos650.erdos_650.variants.erdos_selfridge`, which must
list only `propext`, `Classical.choice`, `Quot.sound` (no `sorryAx`).
CI (`.github/workflows/erdos-650-selfridge.yml`) builds the package,
greps the axiom audit for `sorryAx`/native-decide axioms, and runs the
controls.

`controls.py` is an independent computational check (no shared code
with the Lean proof): for `m = 2, 3` it searches for `M`, verifies
distinctness and the gcd estimate for all grid pairs, solves the CRT
system, and brute-force checks that the multiples in the length-`2N`
interval lie in the predicted `≤ 2m` set (exactly `4` at `m = 2`,
exactly `6` at `m = 3`). Negative controls: dropping a predicted
value breaks containment, and a length-`3N` interval escapes the
predicted set. Boundary controls: bound values at `m = 0, 1, 2`.

Submission to Palomar and any upstream formal-conjectures PR are
Sven's per-action decisions; nothing here has been submitted.
