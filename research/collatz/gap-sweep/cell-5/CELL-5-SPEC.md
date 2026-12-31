# Cell 5 — residue/profile structure of the g = 1 frontier

Gap-sweep cell 5 of 5. PP-0008 gap (NOT Principia — that stays blocked and undefined).
Sources: Svyable/postprint PR #12, commits `6cce04f` (coalescence), `723090f`
(collapse + bridge), `531e519` (homogeneous collapse), `2161936` (affine bridge),
`b2058e5` (cylinder certificates). All identities below were independently
replayed in Python in this cell (`replay_collapse.py` reproduces the 723090f
script's counts exactly: `[24003, 11907, 5973, 5490, 378, 375, 756, 98]`, `4096`;
`census2.py` regenerates the 787 cylinder certificates / 6882 residues exactly).

Lean evidence: `lean/Cell5.lean` — 9 theorems, dependency-free core Lean v4.36.0,
exit 0, zero sorry/admit, axioms standard only (`propext`, `Quot.sound`, and
`Classical.choice` for the wedge pair only). Build: `lean Cell5.lean`.

## 0. The shape (geometry first)

The g = 1 frontier is an **infinite dyadic valuation tree, with runs contracted
into single edges**. A node is a residue class `(r, u mod 2^M)`; a child is the
next valuation (h, then s, then g', then the next block's h', …). Each child
takes about half the parent's mass. The collapse operations are **contractions**:
the (1,1)-run after a g = 1 block (723090f) and the homogeneous (r,1)-run
(531e519) each fold an infinite spine of blocks into one edge labelled by the
terminal valuation. After contraction, what remains is a tree whose nodes are
*exits*; death is a bridge/descent certificate firing at a node; survival is an
infinite path of coin flips. The tree is **self-similar**: every exit block is
again a g = 1 block, so the same analysis recurses — there is no last level,
and no fixed finite horizon closes it (cf. the b2058e5 obstruction: no fixed
synchronous horizon closes the whole g = 1 branch).

The three death mechanisms, in tree language:
- **Descent**: the contracted endpoint drops below `n` (`y_k < n`, or `T²(z) < n`).
- **Bridge**: the contracted run meets a smaller origin `m < n` (odd-h bridge,
  lemma A at a multi-halving exit, cylinder certificates).
- **Inverse**: `n` itself has a smaller predecessor (`3 | u`, i.e. `n = 2 mod 3`;
  `n = 4 mod 9` with `m = (8n-5)/9`, `T³(m) = n`, verified on 55,555 samples).

## 1. The g = 1 congruence (Lean T1, T2)

Setup: `T` the shortcut map, `n = 2^r u - 1`, `u` odd, `r >= 2`,
`g = v2(3^r u - 1)`. **T1** (`g1_congruence`, proved): for `u` odd,
`(3^r u - 1) % 4 = 2` (i.e. `g = 1`) iff

- `r` even and `u = 3 mod 4`, or `r` odd and `u = 1 mod 4`,

i.e. `u = (-1)^(r+1) mod 4`, equivalently `3^(r-1) u = 1 mod 4`.
**T2** (`h_mod4`, proved): from `g = 1` and `r >= 2`,
`(3^(r-1) u - 1) % 4 = 0`, so `h := v2(3^(r-1) u - 1) >= 2`.
Write `w = (3^(r-1) u - 1)/2^h` (odd), `k = floor((h-2)/2)`,
`m = 3^(k+1) w`. **T3** (`climb_formula`, proved):
`T^j(2^r u - 1) = 3^j 2^(r-j) u - 1` for `j <= r`.

## 2. The collapse (Lean T4, T7)

**T4** (`F_step`, `F_step_gen`, proved): one (1,1) block,
`T²(1 + 3 E w) = 1 + 9 (E/4) w` for `8 | E`.
**T7** (`run_formula`, proved): the whole run in one formula,
for `2j+2 <= h`,
`T^(2j)(1 + 3*2^(h-1)*w) = 1 + 3^(j+1) * 2^(h-1-2j) * w`.
At `j = k` the exponent `h-1-2k` is 1 (`h` even) or 2 (`h` odd):

- `h` odd: `y_k = 4m+1`, and `T^(r+2k+4)(n) = T(m)` unconditionally (odd-h meeting).
- `h` even: `y_k = 2m+1`, exit climb `s = v2(y_k+1) >= 2`; if the next block
  has `g' >= 2`, lemma A gives `T^(r+1+2k+s+2)(n) = T^(s+1)(m)`.
  The remaining case is **even `h` with a one-halving exit** — the hard branch.

## 3. The wedge: exact thresholds (Lean T6)

With `3^(r-1) u = 2^h w + 1` exactly, `m < n` and `y_k < n` are linear in `u`:

    (M)  m   < n  <=> (3^(r+k) - 2^(r+h))     * u < 3^(k+1) - 2^h
    (Y)  y_k < n  <=> (3^(r+k) - 2^(r+2k+1)) * u < 3^(k+1) - 2^(2k+2)

**T6** (`wedge_identity` + `wedge_iff`, proved) is the exact identity behind
(M): `2^h*n + 3^(r+k)*u + 2^h = 2^h*m + 2^(r+h)*u + 3^(k+1)`, and the iff
`m < n <=> 3^(r+k)*u + 2^h < 2^(r+h)*u + 3^(k+1)`.
The coefficient sign decides each inequality uniformly over the whole class
(no mixed classes occur: verified computationally for `r <= 30`, all `h` in
the wedge — the smallest-`u` check never flips the coefficient sign).

Survival wedge, per `(r, h)` (`D` = dead by `y_k < n`; `d` = dead by odd-h
bridge; `p` = partial: even `h`, `g' >= 2` half dead, `g' = 1` half lives;
`.` = lives):

    r\h:  2  3  4  5  6  7  8  9 10 11 12 13 14 15 16
    r=2:  p  d  D  D  D  D  D  D  D  D  D  D  D  D  D
    r=3:  p  d  p  d  D  D  D  D  D  D  D  D  D  D  D
    r=4:  .  d  p  d  p  d  p  d  D  D  D  D  D  D  D
    r=5:  .  d  .  d  .  d  p  d  p  d  D  D  D  D  D
    r=6:  .  .  .  .  .  d  .  d  p  d  p  d  p  d  D
    r=7:  .  .  .  .  .  .  .  d  .  d  .  d  p  d  p
    r=8:  .  .  .  .  .  .  .  .  .  .  .  d  .  d  p

Exact thresholds (`r = 2..30`):

- `h†(r)` — smallest odd `h` with `m < n` for ALL `u` (odd-h bridge kills
  `h >= h†`): 3, 3, 3, 3, 7, 9, 13, 15, 17, 21, 23, 27, 29, 31, 35, 37, 41,
  43, 45, 49, 51, 55, 57, 61, 63, 65, 69, 71, 75.
  For `r <= 5` every odd `h` dies (extends 723090f §3, which had `r <= 5`
  via `m < n` only for the cases it checked). Odd `h < h†(r)` survives the
  bridge (`m >= n` for every `u` in the class).
- `k_m^even(r)` — smallest `k` with `m < n` for ALL `u` at even `h = 2k+2`
  (the `g' >= 2` half dies): 0, 0, 1, 3, 4, 6, 7, 8, 10, 11, 13, 14, 15, 17,
  18, 20, 21, 22, 24, 25, 27, 28, 30, 31, 32, 34, 35, 37, 38.
- `Kmax(r)` — largest `k` with `y_k < n` FAILING for large `u` (descent kills
  `k > Kmax`): 0, 1, 3, 4, 6, 7, 8, 10, 11, 13, 14, 15, 17, 18, 20, 21, 22,
  24, 25, 27, 28, 30, 31, 32, 34, 35, 37, 38, 39.
  So the wedge is bounded: survival needs `k <= Kmax(r) ≈ 1.41 r`, i.e.
  `h ≲ 2.82 r`, and odd `h` additionally needs `h < h†(r) ≈ 2.82 r - 10`.

Sharp low-`r` cases (verified by brute force over `u`, §2C):
- **`r = 2`**: `h = 2` exactly (`n = 27 mod 32`); `h = 3` dies by the bridge,
  `h >= 4` by `y_k < n`. Within `h = 2`, the exit block must have `g' = 1`
  (the `g' >= 2` half dies since `m < n` always). So the depth-1 frontier
  at `r = 2` is exactly `n = 27 mod 32` with exit `g' = 1`.
- **`r = 3`**: `h ∈ {2, 4}` (`n = 39 mod 64` or `n = 71 mod 256`); within
  each, again the exit block must have `g' = 1`.

## 4. Exit refinement: the next climb is a coin flip

Within a surviving even-`h` class, the exit climb `s = 1 + v2(m+1)` and the
next block's `g'` are **independent geometric(1/2) variables**:
`P(s = j) = 2^-(j-1)`, `P(g' = j) = 2^-j` (verified by brute force for
`r = 2..6`, e.g. at `r = 2`, `s = 2`: `g' = 1: 8333, 2: 4167, 3: 2083, …`).
So `g' = 1` (live) is exactly half the class; `g' >= 2` dies iff `m < n`
(`k >= k_m^even(r)`), else it lives pending the next block's own analysis.
The frontier is self-similar: the exit block is again a g = 1 block, and the
whole §3 analysis recurses on it.

## 5. The (2,1)-chain residue map (Lean T5)

`H = v2(n+5)`, `ℓ = floor((H-1)/3)`, exit valuation `t = H - 3ℓ ∈ {1,2,3}`:
`t = 1` exit climb 1; `t = 2` exit climb `>= 3`; `t = 3` exit climb 2, `g >= 2`.
Dead `H`: **4, 6, 7, 9, 12, 15, 18** — `t = 1, ℓ <= 2` dies by `T²(z) < n`;
`t = 3, ℓ <= 5` dies by lemma A at `z` (`z < 2n+1`). All other `H` are
live-pending, including `H >= 21, t = 3` (where `z >= 2n+1`, so lemma A gives
a meeting with `m' >= n` — no descent). **T5** (`kill_123`, proved):
`n = 123 mod 256` (the `H = 7` case) is eliminated — `T^8(n) = 243 t + 118 < n`
for `n = 256 t + 123`; the sibling `n = 251 mod 256` survives with third
climb `>= 2`. Note `H = 4` is `n = 11 mod 32`, which is also the odd-`h`
(`h = 3`) death — the two analyses agree, as they must.

## 6. The bridge-bijection census (2161936)

The whole remaining class is in bijection with `z = 2 mod 3`
(`z = (3^(r-1)u-1)/4`), and Collatz ⟺ `B(z) := (z ~ 6z+1)` for all
`z = 2 mod 3` ⟺ every `y = 13 mod 18` terminates. Templates A (`z = 14 mod 16`)
and B (`z = 27 mod 32`) cover, mod 96, only **3 of the 32** classes
`z = 2 mod 3`: **14, 59, 62** — and only conditionally (least-failing `z`
excluded when `h >= 2`, or `h = 1` with `a <= 7` (A) / `a <= 5` (B); the
`h = 1`, large-`a` sliver inside each covered class survives). The other
**29 classes** (`2, 5, 8, 11, 17, 20, 23, 26, 29, 32, 35, 38, 41, 44, 47,
50, 53, 56, 65, 68, 71, 74, 77, 80, 83, 86, 89, 92, 95` mod 96) are untouched
by either template.

## 7. Joint census: all certificates together, depth 8

Symbolic collapsed-block recursion (not the raw orbit — running the raw orbit
to descent is vacuous, since every terminating `n` descends; the first
attempt at this census made exactly that mistake and returned 0 live, which
is a statement about termination below `2^20`, not about the frontier).
Certificates applied at each collapsed block: inverse (`3 | u`, `n = 4 mod 9`),
descent at a block-start, lemma A at odd `x ∈ [n, 2n+1)` with `g >= 2`,
odd-h bridge `m < n`, `y_k < n`, cylinder certificates (first block and at
every block-start in `[n, 2n+1)`).

Over odd `n < 2^20` with `r >= 2`, `g = 1` (131,072 numbers), depth 8:

| outcome | count |
|---|---|
| LIVE to depth 8 | **1,839 (1.40%)** |
| dead: `n = 2 mod 3` | 43,691 |
| dead: odd-h bridge `m < n` | 22,370 |
| dead: lemma A at `x ∈ [n,2n+1)` | 20,617 |
| dead: `n = 4 mod 9` inverse | 14,564 |
| dead: `y_k < n` | 12,305 |
| dead: cylinder, first block | 7,648 |
| dead: descent after `g >= 2` block | 6,263 |
| dead: cylinder at `x ∈ [n,2n+1)` | 1,775 |

Live fraction grows with `r` (the wedge widens): `r=2: 0.53%`, `r=3: 1.05%`,
`r=4: 1.97%`, `r=5: 3.12%`, `r=6: 5.13%`, `r=7: 5.91%`, `r=8: 9.08%`,
`r=9: 10.35%`, `r=10: 14.06%`, `r=11: 17.97%`, `r=12: 23.44%`.
Smallest live: `27, 91, 703, 1819, 2151, 2215, 2287, 4255, 4263, 4591, …`.
Live residue classes mod 1024: **47 of 512** odd classes
(`27, 31, 47, 71, 91, 103, 111, 127, 155, 159, 167, 191, 231, 239, 251,
283, 303, 327, 359, 415, 447, 495, 511, 543, 559, 603, 623, 639, 667, 671,
679, 703, 743, 751, 763, 767, 795, 839, 859, 871, 879, 927, 935, 959, 1007,
1019, 1023`).

**Depth accounting (a finding, not a caveat to hide):** a depth-8 "live"
verdict consumes 35–71 valuations along its recursion (median 46). So it is
a statement about the class `n mod 2^D` with `D ≈ 46`, not about `n mod 2^20`
— verified directly: only 98/1839 live verdicts survive the lift
`n → n + 9·2^20` (the `9` preserves `n mod 9`; the naive lift `n + 2^20`
fails for the trivial reason that it changes `n mod 3`). The frontier's
live classes live at increasing 2-adic depth, ~6 bits per recursion level.
"Live to depth 8" is exact for the integers tested; as a class statement it
must be read at the depth the recursion actually consumes.

## 8. Verdict and next lemma

**Shape found and proved at the residue level.** The g = 1 frontier is the
dyadic valuation tree above: exact `g = 1` congruence (T1), exact collapse
formulas (T3, T4, T7), exact wedge thresholds (T6 + tables), exact exit
statistics (§4), exact (2,1)-chain table (§5), exact template census (§6),
and a joint depth-8 census (§7). Nothing here is a Collatz solution, and
nothing is claimed as one: every "live" verdict is survival against the
listed certificates to a stated depth, and the tree is infinite — the
frontier does not close at any fixed depth.

**Next lemma (highest leverage): the odd-h meeting identity.**
With `y_k = 4m+1` (`h` odd), prove in Lean, for `n = 2^r u - 1`, `r >= 2`,
`g = 1`, `h = v2(3^(r-1) u - 1)` odd, `k = (h-2)/2`, `m = 3^(k+1) w`:
`T^(r+2k+4)(n) = T(m)`. Ingredients are all in hand: T3 (climb), T7 (run
formula, giving `y_k = 4m+1`), and the three-step `OEE` computation
`T(4m+1) = 6m+2`, `T² = 3m+1`, `T³ = (3m+1)/2 = T(m)`. This closes the
odd-h branch as a Lean theorem (the `m < n` comparison is then T6).
Second: the **even-`h` one-halving exit bridge** — a smaller-origin meeting
for the surviving branch, sharpest at `r = 2, h = 2` and `r = 3, h ∈ {2,4}`
with exit `g' = 1`. That is the hardest surviving cell in the tree, and
the place where a new idea (not a finer enumeration) has to land.

## 9. Files

- `CELL-5-SPEC.md` — this document.
- `lean/Cell5.lean` — 9 proved theorems (T1–T7 above), core Lean v4.36.0,
  no dependencies. `g1_congruence`, `h_mod4`, `F_step`, `F_step_gen`,
  `kill_123`, `wedge_identity`, `wedge_iff`, `climb_formula`, `run_formula`.
  Axiom audit: `[propext, Quot.sound]` for seven; `[propext,
  Classical.choice, Quot.sound]` for `wedge_identity`/`wedge_iff`. Zero sorry.
- `replay_collapse.py` — independent replay of 723090f §4 (exact counts).
- `wedge.py`, `wedge2.py`, `thresholds.py` — wedge table, odd-h status,
  thresholds `h†` / `k_m^even` / `Kmax`, exit `(s, g')` split.
- `census.py` — (2,1)-chain H-table, template census, `n = 4 mod 9`
  inverse verification (55,555 samples). Contains the superseded first
  (vacuous) raw-orbit census — kept as a record of the corrected mistake.
- `census2.py` — cylinder regeneration (787 / 6882, exact) + symbolic
  collapsed-block recursion census, depth 8.
- `census3.py`, `census4.py` — live-class details, per-`r` fractions,
  lift-stability, consumed-depth distribution.
