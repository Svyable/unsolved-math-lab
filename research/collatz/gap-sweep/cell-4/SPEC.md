# Cell 4 — cycle-side constraints: spec

Date: 2026-12-10. Cell 4 of the Collatz-gap matrix sweep (PP-0008 gap, NOT Principia).
Sources (read firsthand, authoritative):
- `Svyable/postprint` commit `6cce04ff` — PP-0008 arbitrary-climb coalescence note
  (`research/collatz-arbitrary-climb-coalescence-20261209.md`).
- `Svyable/postprint` commit `723090fa` — one-halving collapse + bridge note
  (`research/collatz-one-halving-bridge-20261209.md`). PR #12 in that repo
  (note: the task brief said `Svyable/formal-papers-2026`; the notes actually
  live in `Svyable/postprint` — verified by commit lookup; `formal-papers-2026`
  has no such commits or PR).
- Blocked-Principia context: `~/workspace/collatz/COLLATZ-214-PIN.md` (not used).
- Coordinator's Lean certification of identity A (in progress, do NOT duplicate):
  `~/workspace/collatz/pp0008-cert/Coalescence.lean` (v4.36.0, core only).

Shortcut map throughout: `T(n) = n/2` if `n` even, `(3n+1)/2` if `n` odd, on `ℕ`.

## 1. The shape (geometry first)

A cycle is a closed loop; its least element is a **local minimum of its own
forward orbit** — every iterate returns to a value `≥ n`. That is the whole
shape. The PP-0008 machinery produces two kinds of facts about a *least
nonterminating origin*, and they behave differently at the cycle boundary:

- **DESCENT facts** — "some iterate of `n` is `< n`". These are *orbit-internal*:
  the small point is itself an iterate of `n`, hence on the cycle, hence `≥ n`
  — contradiction. **Every descent fact transfers verbatim to cycle minima.**
- **MEETING facts** — "some smaller `m < n` has its orbit *join* `n`'s orbit"
  (the coalescence identity, the odd-`h` bridge, Theorem B's envelope).
  The small point `m` is in the **basin**, not on the cycle: `m < n` already
  implies `m ∉ C`. The meeting contradicts least-*nonterminating-origin*
  minimality, but it is **consistent** with least-*cycle-element* minimality.
  **No meeting fact transfers to cycle minima.** This is a fork, not a gap in
  technique: the two minimality notions differ exactly at the basin boundary.

So the cell's output is: the descent half of the bridge, transferred exactly;
the meeting half, bottled as an obstruction with the precise missing lemma
("basin minimum lies on the cycle" — false; witness below).

## 2. Pin: what a nontrivial cycle is here

- A **cycle** is a finite orbit: `∃ k > 0, T^k(n) = n`.
- **Nontrivial** means not the `{1,2}` cycle: under `T`, `T(1) = 2, T(2) = 1`,
  so the trivial cycle's odd point is `1`. Nontrivial ⟺ odd least element `n > 1`.
- **Least element** `n = min C`: `n` odd, `n > 1`, periodic, and
  `∀ j, n ≤ T^j(n)` — every forward iterate is `≥ n`.
- Lean def (`CycleMin.lean`): `CycleMin n := n % 2 = 1 ∧ 1 < n ∧
  (∃ k, 0 < k ∧ iter T k n = n) ∧ ∀ j, n ≤ iter T j n`.
  The proved lemmas use only the minimality clause `∀ j, n ≤ T^j(n)` (plus
  odd, `> 1`); the period witness is carried for faithfulness. The least
  element of any nontrivial cycle satisfies `CycleMin`.

Blocks: an odd `x = 2^r u − 1` (`u` odd, `r ≥ 1`) has *climb* `r` and
*halving count* `g = v₂(3^r u − 1)`; the next odd point is
`y₀ = (3^r u − 1)/2^g`. A `(2,1)` block is `r = 2, g = 1`, i.e. `x ≡ 11 (mod 16)`,
with endpoint `G(x) = (9x+5)/8`.

## 3. Constraints on the least element (all exact-verified in `verify.py`)

Let `n` satisfy `CycleMin n`. Write its first block as `n = 2^r u − 1`
(`u` odd, `r ≥ 1`), `g = v₂(3^r u − 1)`, `h = v₂(3^(r−1) u − 1)` (for `r ≥ 2`).

**C0 — first climb.** `n ≡ 3 (mod 4)`, i.e. `r ≥ 2`. (Lean: `cycleMin_mod_four`.)
Proof: if `n ≡ 1 (mod 4)` then `T²(n) = (3n+1)/4 < n` for `n > 1`, an iterate
below `n`. Descent.

**C1 — climb-1 bound (master descent lemma).** Every odd iterate `z` of `n`
with `z ≡ 1 (mod 4)` satisfies `z ≥ (4n−1)/3`, i.e. `4n ≤ 3z + 1`.
(Lean: `cycleMin_climb_one_bound`.) Proof: `T²(z) = (3z+1)/4` is the iterate
`T^(j+2)(n)`, so `≥ n`. This is the engine behind C0, C5, C6.

**C2 — first-block `(r,g)` table.** The next odd point `y₀ = (3^r u−1)/2^g` is an
iterate, so `y₀ ≥ n`, i.e. `2^g·(2^r u − 1) ≤ 3^r u − 1`, which forces
`2^(r+g) ≤ 3^r ∨ 2^g·(2^r − 1) ≤ 3^r − 1`. (Lean: `first_block_bound` +
`cycleMin_first_block`.) In particular `g = 1` for `r ∈ {2,3}`; `g ≤ 2` for
`r ∈ {4,5}`; `g ≤ 3` for `r ∈ {6,7,8}` (table verified for `r ≤ 8, g ≤ 6`,
analytic condition matches exactly). Note this is *stronger* than the
coalescence route for `r ∈ {2,3}`: there `g ≥ 2` is excluded by direct descent
`y₀ < n`, no meeting argument needed.

**C3 — collapse height.** `h < 4r + 2` where `h = v₂(3^(r−1)u − 1)`.
(Descent, via the bridge's `y_k < n` bound; Lean: not yet — the `y_k` formula
is the coordinator's bridge certification; the `r = 2, 3` cases below are
proved directly instead.)

**C4 — small-`r` heights (cycle versions, proved in Lean).**
- `r = 2 ⟹ h ≤ 3` (i.e. `¬ 16 ∣ 3u−1`): `h ≥ 4` gives `T⁵(n) = (27u−1)/8 < n`
  by one `(1,1)` block after `y₀`. Descent. (Lean: `r2_h4_descent`.)
- `r = 3 ⟹ h ≤ 5` (i.e. `¬ 64 ∣ 9u−1`): `h ≥ 6` gives `T⁸(n) = (243u+5)/32 < n`
  by two `(1,1)` blocks after `y₀`. Descent. (Lean: `r3_h6_descent`.)
- **Odd `h` survives for cycles**: `r = 2, h = 3` and `r = 3, h ∈ {3,5}` have
  NO descent point below `n` anywhere in the `(1,1)` chain (verified: all
  chain points `> n`; the odd-`h` bridge only gives a meeting `m < n`,
  `T^·(n) = T(m)` — basin, not cycle). So the bridge's least-origin
  conclusions `r=2 ⟹ h=2` and `r=3 ⟹ h ∈ {2,4}` do **not** transfer; the
  cycle versions are `h ∈ {2,3}` and `h ∈ {2,3,4,5}` respectively.

**C5 — the 123 (mod 256) elimination transfers.** `n ≢ 123 (mod 256)`.
(Lean: `cycleMin_not_123_mod_256`.) Proof: `n ≡ 123 (mod 256)` gives two
consecutive `(2,1)` blocks, endpoint `z = (81n+85)/64 ≡ 1 (mod 4)`, and
`T⁸(n) = T²(z) = (243n+319)/256 < n` — an iterate below `n`. Descent.
Surviving branch: `n ≡ 251 (mod 256)` has `z ≡ 3 (mod 4)`, third climb `≥ 2`;
the third block's `g` is unconstrained by current machinery (see §4).

**C6 — NEW: G-chain exit valuation 1 excluded for `ℓ ∈ {1,2}` (descent).**
The bridge note excludes only exit valuation 3 (climb 2, `g ≥ 2`) for `ℓ ≤ 5`,
via meeting (Lemma A). But exit valuation 1 (`z ≡ 1 mod 4`) is excluded by
*pure descent* for short chains: `T²(z) = (3z+1)/4 < n ⟺ 3(9/8)^ℓ(n+5) < 4n+14`,
which holds for `ℓ = 1` (`n ≡ 11 mod 32`: `T⁵(n) = (27n+23)/32 < n`) and
`ℓ = 2` (`n ≡ 123 mod 256`: same as C5), and fails for `ℓ ≥ 3`. Sharp at
`ℓ ≤ 2`. (Lean: `cycleMin_not_11_mod_32` + C5.) This narrows the bridge's
"explicitly named exit types" for cycles: for `ℓ ≤ 2`, exit valuation 1 is
gone by descent, while valuations 2 (climb `≥ 3`) and 3 (climb 2, `g ≥ 2`)
survive — valuation 3 is excluded for least origins only by meeting (§4).

**C7 — second block.** If the second block has climb `s = 1` and `g' ≥ 2`, then
its endpoint is `< n` (descent, verified). So a `(1, g')` second block forces
`g' = 1`, and then C1 applies to `y`: `y ≥ (4n−1)/3`. The note's "next `g = 1`"
for the `r = 2` branch is therefore *partly* descent (the `s = 1` case) and
partly meeting-only (the `s ≥ 2` case) — split recorded, not blurred.

## 4. The obstruction (bottled precisely)

The following least-origin constraints do **NOT** transfer to cycle minima, and
no proof can make them transfer — the obstruction is logical, not technical:

| Least-origin fact | Why it dies at the cycle boundary |
|---|---|
| Odd-`h` bridge: `m < n`, `T^·(n) = T(m)` (bridge §2, `r ≤ 5`) | `m` is in the basin; `m < n ⟹ m ∉ C`. No iterate of `n` is `< n`. |
| Exit valuation 3 excluded for `ℓ ≤ 5` (bridge §3) | Same: Lemma A supplies a smaller *origin*, i.e. a basin point. |
| Theorem B: every odd orbit point in `[n, 2n+1)` has `g = 1` | Its proof is "else `(x−1)/2 < n` is nonterminating" — basin. |
| `n ≢ 2 (mod 3)` (note §2) | `(2n−1)/3 < n` maps to `n` in one step — basin. |
| `r = 2 ⟹ h = 2`, `r = 3 ⟹ h ∈ {2,4}` | Odd-`h` cases excluded only by the meeting bridge. |

**Missing lemma that would unblock the meeting half:** a proof that the basin
minimum is attained on the cycle, i.e. that a smaller element meeting the
orbit must itself lie on the cycle. That is **false as stated**: e.g. `n = 11`
(`≡ 2 mod 3`) has `(2·11−1)/3 = 7 < 11` with `T(7) = 11` — a smaller element
whose orbit joins `n`'s in one step, with no cycle membership. (For a genuine
cycle minimum the same shape holds: any odd predecessor `(2z−1)/3` of a cycle
point `z ≡ 2 mod 3` is a smaller basin element.) The meeting half can only be
recovered by a *different* argument — e.g. a second descent hidden inside the
meeting, or a counting/budget argument over the whole cycle (the cycle
equation `3^R < 2^(R+G)` and `n+1 = B·2^(R+G)/(2^(R+G) − 3^R)` are the ambient
constraints, untouched here). That is the next lemma, not this cell's.

## 5. Verdict

**Shape found + proved (descent half), obstruction bottled (meeting half).**
Lean-certified in `CycleMin.lean` (v4.36.0, core only, exit 0, zero sorry,
standard axioms only — see `CERT.md`): C0, C1, C2, C4 (`r=2,3`), C5, C6
(`ℓ=1`). C7 (second block) is exact-Python-verified only (`verify.py` C2b),
not yet Lean-certified. C3 in full generality awaits the coordinator's bridge
certification (the `y_k` formula); its `r=2,3` cases are proved directly here.
Nothing here is a solved conjecture and nothing goes to Palomar: this is a
constraint package (a reduction input), not a solution. Next lemma: a
cycle-wide budget that turns a meeting into a descent — i.e. show that some
odd-`h` meeting forces an iterate below `n` somewhere else on the cycle, or
prove the odd-`h` exit impossible via the cycle equation.

## 6. Files

- `SPEC.md` — this file.
- `verify.py` — exact integer replay of every numeric claim (exit 0).
- `CycleMin.lean` — Lean certification (core only, v4.36.0).
- `lean-toolchain` — `leanprover/lean4:v4.36.0`.
- `CERT.md` — build + axiom-audit trace.
