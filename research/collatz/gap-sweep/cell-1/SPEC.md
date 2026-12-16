# Cell 1 — Even-valuation exit: the second meeting identity (M2) and the iterated bridge

Status: **shape found, M2 proved (Lean-certified in `EvenExit.lean`), smaller-origin scope
pinned, obstruction bottled.** The exit is closed as a *procedure* on every tested instance
(9,123/9,123); uniform termination of the iteration is the pinned open next lemma.

Sources (authoritative, read directly):
- PP-0008 note: Svyable/postprint `6cce04ff`, `research/collatz-arbitrary-climb-coalescence-20261209.md`
  (Lemma A: arbitrary-climb coalescence; Theorem B: low-orbit envelope; R(n) reduction candidate).
- Bridge note: Svyable/postprint `723090fa`, `research/collatz-one-halving-bridge-20261209.md`
  (§1 chain-collapse, §2 odd-h meeting + even-h multi-halving bridge, §3 least-counterexample
  reductions, §5 remaining target). PR #12, branch `research/collatz-g2-frontier-20261209`.
- Principia stays blocked and separate (see `~/workspace/collatz/COLLATZ-214-PIN.md`); nothing
  here touches it.

Conventions: `T` is the shortcut Collatz map (`T(n) = n/2` for even `n`, `(3n+1)/2` for odd `n`);
`T^k` is iteration; `v2` is the 2-adic valuation; `Term(n)` means some iterate reaches 1.

## 1. The exit (exact)

Setup from §1: `n = 2^r u − 1`, `r ≥ 2`, `u` odd, `g = v2(3^r u − 1) = 1`.
`h = v2(3^(r−1)u − 1) ≥ 2`, `w = (3^(r−1)u − 1)/2^h` odd, `k = ⌊(h−2)/2⌋`, `m = 3^(k+1) w`,
`y_j = T^(r+1+2j)(n) = 1 + 3^(j+1) 2^(h−1−2j) w` for `0 ≤ j ≤ k`.

**Exit.** `h` even. Then `y_k = 2m + 1` with `m` odd. Let `s = v2(y_k+1) ≥ 2`,
`u' = (y_k+1)/2^s` odd, `g' = v2(3^s u' − 1)`. The exit is the case **`g' = 1`**:
the block at `y_k` has climb `s ≥ 2` followed by exactly one halving. (If `g' ≥ 2`,
Lemma A already bridges to `m`; that case is not the exit.)

## 2. The shape (geometry first)

The exit is a **twin fork**. `y_k = 2m+1` and `m = 2^(s−1)u' − 1` are twins: same odd part
`u'`, climbs differing by 1. Their orbits do **not** meet — they are separated by the exact
affine relation `T^(s+1)(y_k) = 3·T^s(m) + 1` (Lemma: twin affine relation). The obstruction
is that separation: the `3x+1` twist, not a missing computation.

One level down the fork, the twist resolves into a **funnel**: with
`g_m = v2(3^(s−1)u' − 1)` and `B = (3^(s−1)u' − 1)/2^(g_m)` (odd),
`z = T^(s+1)(y_k) = 1 + 3·2^(g_m−1)·B`. The point `z` has the same §1 chain form
(`z − 1 = 3·2^(g_m−1)·B`), so it runs a (1,1)-chain of length `k' = ⌊(g_m−2)/2⌋`,
each block multiplying the excess by `3/4`. The parity of `g_m` decides the outcome:
odd → meeting, even → a new exit (recursion). The funnel always ends — in the sweep,
in ≤ 8 rounds at one level, ≤ 44 iterated steps — but it ends in one of two places:
a smaller origin (closed) or a larger origin (useless meeting).

Key lemma (twin): `g' = 1` forces `g_m ≥ 2`. Proof: `g' = 1` means `3^s u' ≡ 3 (mod 4)`,
hence `3^(s−1)u' ≡ 1 (mod 4)`, hence `4 ∣ 3^(s−1)u' − 1`.

## 3. The second meeting identity M2 (exact statement)

Let `y = 2^s u' − 1` be any exit point (`s ≥ 2`, `u'` odd, `g' = v2(3^s u' − 1) = 1`),
`g_m = v2(3^(s−1)u' − 1) ≥ 2` (twin lemma), `B = (3^(s−1)u' − 1)/2^(g_m)` odd,
`k' = ⌊(g_m−2)/2⌋`, `m' = 3^(k'+1)·B`.

**Theorem M2.** If `g_m` is odd, then
`T^(s+1+2k'+3)(y) = T(m')`.
Equivalently from the original `n`: `T^(r+1+2k+s+1+2k'+3)(n) = T(m')`.

Proof sketch (full proof in `EvenExit.lean`, zero sorry, standard axioms only):
`T^s(y) = 3^s u' − 1`, `T^(s+1)(y) = z = (3^s u' − 1)/2`, `z − 1 = 3·2^(g_m−1)·B`.
The (1,1)-chain gives `T^(2j)(z) = 1 + 3^(j+1)·2^(g_m−1−2j)·B` for `j ≤ k'`
(each step legal since the exponent stays ≥ 3 before the last). `g_m` odd gives the
end exponent `2`, so `T^(2k')(z) = 4m' + 1`, and `T³(4m'+1) = T(m')` (direct computation).

**Theorem R2 (recursion).** If `g_m` is even, then `T^(s+1+2k')(y) = 2m' + 1`,
a new exit point (climb `s' = v2(2m'+2) ≥ 2`); the analysis recurses with twin `m'`.
Its block's halving count `g'' = v2(3^(s')u'' − 1)` is `1` (recurse again) or `≥ 2`
(Lemma A bridges to `m'`).

## 4. Smaller-origin scope (exact, non-uniform)

M2 bridges to a **strictly smaller origin iff `m' < n`**. The exact predictor is
`m'/n ≈ (3/2)^(r+s−1) · (3/4)^k · (√3/2)^(g_m) / (4√3)`:
`m' < n` iff `(r+s−1)·ln(3/2) + k·ln(3/4) + g_m·ln(√3/2) < ln(4√3)`,
verified exact (0 failures) on all 2,070 M2 instances in the sweep. The scope is
**non-uniform**: `m' < n` in only **823/2,070 (40%)** of M2 cases; `m' ≥ n` in 1,247.
The seesaw: `r+s` push up, `k+g_m` push down. No uniform sub-regime by `(s, g_m)` alone:
`m' < n` rates are ~40% at every `s` and every `g_m` (see `explore_exit.py` output).

**Bottled obstruction (smallest): `n = 103`** (`r=3, h=2, u=13`): exit `y_k = 175`,
`s=4`, `g_m=3` (odd), M2 fires with `m' = 111 > 103`. The meeting is exact —
`T^12(103) = T(111) = 167` — but the origin is larger, so it does not close `103`
as a least counterexample. (Note: `103` is in fact excluded by forward descent at
step 49 — `T^49(103) = 61 < 103` — but that is computation, not an identity; the
identity route must go through the iteration below.)

## 5. The iterated bridge F (the advance)

**Definition.** For an odd origin `w`, `F(w)` is the meeting origin from `w`'s block
analysis: if its block has `g ≥ 2`, `F(w) = (w−1)/2` (Lemma A); if `g = 1`, run the
exit cascade (M2/R2 rounds) until a meeting fires, `F(w) = m'` (the meeting origin).
Meetings compose: from `T^a(n) = T^b(w)` and `T^{a_w}(w) = T^{b_w}(F(w))` one gets
an exact meeting `T^{a'}(n) = T^{b'}(F(w))` (step-count arithmetic in `iterate_stats.py`,
verified by direct evaluation at every step). Iterate `w ← F(w)` until `w < n`.

**Sweep results** (exact integer replay, every composed meeting asserted by evaluation):
- Structured sweep: 6,123 exit instances (`r ∈ [2,64]`, `h` even `∈ [2,128]`,
  `u ∈ {u0, u0+2^(h+1), u0+3·2^(h+1)}`): **all closed** — descent 2,191; round-0
  smaller-origin meeting 148; iterated meeting 3,784; cycles 0; runaways 0.
- Random-u sweep: 3,000 further exit instances (random `u`, `r ≤ 40`, `h ≤ 58`):
  **all closed** — descent 843; round-0 meeting 93; iterated 2,064.
- Iteration counts 0–44 (max composed step-count 517). Special branches from §5:
  `r=2,h=2`: `n=27` closes in 4 iters (`T^59(27) = T(15)`), `n=123` round-0
  (`T^9(123) = T(39)`); `r=3,h∈{2,4}`: `n=103` in 3 iters (`T^41(103) = T(81)`),
  `n=231` round-0, `n=71` in 4 iters, `n=327` in 1, `n=839` in 1.

So the exit is closed **as a procedure with exact identity-certificates** on 9,123/9,123
tested instances. What the procedure is NOT: a uniform theorem. Intermediate origins
balloon — max observed `w/n` along an iteration is `7.75×10¹¹` (at `n ≈ 2.67×10²⁰`,
`r=63`, 44 iters) — before crashing below `n`. No monotone measure is known.

## 6. The remaining gap — next lemma (pinned, open)

**Uniform termination of the F-iteration.** Prove: for every `n` satisfying R(n)
(PP-0008 §2) whose §1 exit is even-`h`, the F-iteration from its exit lands on an
origin `< n` in finitely many steps. Equivalently: the orbit's descent below `2n`
is always captured by the twin/meeting construction before the walk can run away.
Status: OPEN. The sweep is evidence, not proof; a uniform bound on iteration count
or a decreasing measure would close it. This is the uniformity gap (AGENTS.md:
eliminate the uniformity gap, don't just shrink it) and the precise next target.
A counterexample would be an `n` whose F-iteration cycles or runs away — none seen
in 9,123 instances.

## 7. Certification & replay

- `EvenExit.lean`: M2, R2, twin lemma, witness extraction, chain formula — core Lean
  only (`import Init`), Lean 4.36.0, exit 0, zero sorry, no warnings. Axiom audit
  (Dec 10, 2026, `#print axioms`): `second_meeting`, `recursion_step`,
  `twin_halving_ge_two` depend only on `[propext, Quot.sound]`;
  `exists_witness_of_four_dvd` on `[propext, Classical.choice, Quot.sound]`.
  Build: `cd cell-1 && lean EvenExit.lean` (toolchain pinned by `lean-toolchain`).
- `explore_exit.py`: §1/§2 sanity replay (matches the note's counts exactly) + M2/R2
  verification on 6,123 exits + smaller-origin scope + cascade classification.
- `iterate_stats.py`: iterated-bridge sweep (6,123 structured + 3,000 random) +
  iteration-count distribution + special branches.
- The coordinator's PP-0008 certification (Lemma A) is a separate track — now a lake
  project at `~/workspace/collatz/pp0008-cert/` (`src/PP0008Cert/Coalescence.lean`);
  this file is self-contained and does not import it.
- Delivery: M2/R2 are proven identities (a legitimate reduction-step deliverable,
  labelled as such — NOT a solved conjecture, NOT for Palomar). The iterated bridge
  is a verified procedure, not a uniform theorem; uniform termination is open (§6).
