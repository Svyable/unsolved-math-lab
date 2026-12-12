# Joint 2 insertion matching: exact deletion cost, localized rigidity, and the D-gap wall

2026-12-12 · Lane 2. **Verdict: EXACT WALL.** The insertion-conflict mechanism
is proved exactly (written + brute-force + Lean arithmetic core), and it
localizes to profile holes, but it proves *rigidity* (expensive holes when
short differences are mostly present), not a uniform positive normalized
D-gap. The cheap hole that would convert it into a D-gap is equivalent to
the D-gap itself (§4). No ε/δ/D-gap/coefficient for Erdős #30 claimed, no
Palomar/upstream submission. Labels: [proved-written] [Lean] [exact-computation]
[open].

## 1. Conflicts and the exact deletion cost [proved-written]

`A` finite Sidon set of integers (pairwise sums `a+b`, `a≤b`, distinct),
`x ∉ A` any integer hole. Ordinary and reflected conflicts:

    T(x) = {(a,b,c) ∈ A³ : b ≤ c, x + a = b + c},   C = |T(x)|
    R(x) = {(b,c) ∈ A² : b ≤ c, b + c = 2x}

**Lemma 1.** `D ⊆ A` hits every conflict in `T(x) ∪ R(x)` iff
`(A∖D) ∪ {x}` is Sidon. Hence minimum deletion cost `τ(x)` = minimum
hitting set of `T ∪ R`.
*Proof.* Old–old sums are distinct (subset of Sidon). New sums are `2x` and
`x+a`; `x+a = x+a'` forces `a=a'`. New–old collisions are exactly
`x+a = b+c` (ordinary) and `2x = b+c` (reflected). ∎

**Lemma 2 (roles disjoint; degree ≤ 2; reflected separate).**
(i) In an ordinary conflict, `a ∉ {b,c}` (else `x ∈ A`).
(ii) Each `e ∈ A` lies in ≤ 2 ordinary conflicts: ≤ 1 singleton-side
(`x+e = b+c`: the sum `x+e` has ≤ 1 representation `b≤c`) and ≤ 1 pair-side
(`x+a = e+f` with `f` the other pair element, `f=e` allowed: then
`a - f = e - x ≠ 0`, and a nonzero difference has ≤ 1 ordered
representation in a Sidon set — two would give equal sums
`a+f' = a'+f` of distinct unordered pairs).
(iii) `|R(x)| ≤ 1` (sum `2x` has ≤ 1 representation). The reflected
conflict is genuinely separate: degree 3 occurs only through it
(Bose–Chowla `p=31`, `x=599`, element `0` in `(0,264,335)`, `(710,0,1309)`,
and reflected `(0,1198)` [exact-computation]).

**Theorem 3 (deletion cost = #conflicts − max matching).** Let `G` be the
overlap graph: vertices `T(x)`, one edge per `e ∈ A` lying in exactly 2
ordinary conflicts, joining them (elements in exactly 1 conflict are loops).
Let `ν` = maximum matching size of `G`. Then ordinary deletion cost

    τ'(x) = C − ν,        τ(x) = τ'(x) + ε,  ε ∈ {0,1},

with `ε = 0` iff some minimum ordinary hitting set meets the reflected
pair (or `R` is empty); exactly
`τ = min(τ'+1, 1+τ'(T∖b), 1+τ'(T∖c))` for `R = {(b,c)}`, where `T∖e`
drops conflicts containing `e`.
*Proof.* Hitting `T` = edge cover of `G` with loops allowed (choose
elements covering all conflict-vertices; degree ≤ 2 is what makes an
element an edge/loop). Upper: a maximum matching plus one loop/edge per
unmatched vertex covers with `ν + (C−2ν) = C−ν` elements (isolated
vertices of `G` cost 1 each, matching contribution 0). Lower (Gallai): a
minimum cover `F` is a forest of stars plus loops — a cycle edge or the
middle edge of a 3-edge path is removable — so
`|F| = C − (#components)`, and one edge per non-loop component is a
matching of size `≥ C − |F|`; hence `ν ≥ C − τ'`. Reflected: `τ ≥ τ'`,
`τ ≤ τ'+1` (add `b`), and case analysis on whether an optimal `D`
contains `b`, contains `c`, or neither gives the displayed formula. ∎

Corollaries [Lean `deletion_cost_bounds`]: `C ≤ 2τ'` (matching at most
halves the conflict count), `τ' ≤ τ ≤ τ'+1 ≤ C+1`. Factor 2 is sharp in
genuine Sidon sets: matching-saturated holes (`τ' = ⌈C/2⌉`, `C ≥ 4`) are
83/144 for Singer `p=13`, 113/367 for greedy `N=500` [exact-computation].
`ε=1` is common, not negligible: 2223 of 2500 reflected holes at
Bose–Chowla `p=101` pay the extra deletion.

## 2. Localization to profile holes [proved-written + Lean composition]

For a scale `H ≥ 1` and hole `x`, let
`n_H(x) = #{a ∈ A : 0 < |x−a| ≤ H}` (profile density at `x`),
`P_H(x) = #{a : 0 < |x−a| ≤ H, |x−a| ∈ A−A}` (present-distance neighbours),
`D_H = #{1 ≤ d ≤ H : d ∉ A−A}` (missing short differences).

**Theorem 4.** `n_H(x) ≤ 2D_H + 4τ'(x)`, i.e. `4τ'(x) ≥ n_H(x) − 2D_H`.
*Proof.* Each present-distance neighbour `a` maps to an ordinary conflict:
with `d = |x−a| = v−u` the unique representing pair, `a<x` gives
`x+u = a+v` and `a>x` gives `x+v = a+u`; in both cases `a` lies in the
pair side, so each conflict has ≤ 2 preimages and `P_H(x) ≤ 2C`.
Neighbours not counted by `P_H` have missing distance, each missing `d`
excluding ≤ 2 neighbours `x±d`, so `n_H ≤ P_H + 2D_H`. Compose with
`C ≤ 2τ'` [Lean `localized_hole_bound`]. ∎

So under a forced profile (dense neighbourhood `n_H(x)` at scale
`N^{1/4}`, `H ~ N^{3/4}`) *and* small missing-difference defect `D_H`,
every profile hole is expensive: `τ(x) ≥ τ'(x) ≥ (n_H(x)−2D_H)/4`.
This is a rigidity statement. It is the correct localized form; the
global average is not (§3).

## 3. Global average does not pay [exact-computation]

Native controls (Bose–Chowla, Singer planar difference sets via
`GF(p³)` trace) and foreign control (greedy maximal Sidon), all holes in
`[0,M]`, `M = max A` (greedy: `M=N`); windows left/mid/right at width
`M^{3/4}`. Full table from `insertion_matching_check.py` (`python3 -O`):

| family | k | C avg | τ avg | τ min | τ min left/mid/right |
|---|---|---|---|---|---|
| Bose–Chowla p=101 | 101 | 16.580 | 13.140 | 0 | 0 / 0 / 0 |
| Bose–Chowla p=61 | 61 | 9.911 | 7.950 | 0 | 0 / 0 / 0 |
| Singer p=31 | 32 | 9.832 | 6.720 | 4 | 4 / 4 / 4 |
| Singer p=23 | 24 | 7.344 | 5.100 | 2 | 3 / 3 / 3 |
| Greedy N=2000 (maximal) | 35 | 6.554 | 5.013 | 1 | 3 / 2 / 1 |

Bose–Chowla has `C`-average `≈ k/6` yet insertable holes (`τ=0`) in
*every* localized window (8/20/5 holes with `τ≤1` in left/mid/right at
`p=101`); Singer at comparable average has no cheap hole anywhere;
greedy maximality forces `τ≥1` but still admits `τ=1` holes. Average
conflict count, even window-localized, does not determine minimum
deletion cost. Profile hypotheses must do real arithmetic work to
exclude Bose–Chowla-type cheap holes — density of the window alone
cannot (Bose–Chowla windows are uniformly dense at their scale).

## 4. The exact wall: cheap hole ⇔ D-gap [proved-written]

Theorem 4 rearranges to a D-gap deduction *if* a cheap profile hole is
supplied: `τ'(x) ≤ T` and `n_H(x)` large force
`D_H ≥ (n_H(x) − 4T)/2` [Lean `cheap_hole_forces_missing`]. But

    τ'(x) ≥ C/2 ≥ P_H(x)/4,

so `τ'(x) ≤ T` already implies `P_H(x) ≤ 4T`, i.e.
`D_H ≥ (n_H(x) − P_H(x))/2 ≥ (n_H(x) − 4T)/2` — the conclusion.
**Any independent proof of a cheap hole at the required scale
`T < n_H(x)/4 − ηN^{1/4}` must already bound `P_H(x)`, equivalently
`D_H`: the insertion-matching route to a uniform D-gap is circular.**
Matching saturation (§1) shows the constant `1/4` in `τ' ≥ P_H/4`
cannot be improved by overlap-graph structure alone; reflected `ε`
only adds `≤1`. What the mechanism *does* pay for is the opposite
direction: cardinality-preserving augmentation of a native core toward
a forced profile must insert profile holes cheaply, and Theorem 4
prices that at `≥ (n_H − 2D_H)/4` deletions — rigidity against
construction lanes, not a D-gap for arbitrary near-extremal `A`.

**Next flip [open]:** an independent cheap-hole/swap theorem (e.g.
extremality in `[0,N]` plus profile forcing a hole `x` whose conflicts
are hit by `o(n_H(x))` profile elements for a reason *other* than
missing distances), or a direct profile bound on `P_H(x)`. Either is
equivalent in strength to the D-gap step it would feed; neither follows
from conflict counting, matching, or averages.

## 5. Verification

- `insertion_matching_check.py` (`python3 -O`, explicit guards):
  exhaustive 463 Sidon subsets of `[0,11]` × 5914 holes in `[−2,13]`,
  formula `τ = τ'+ε` vs independent brute-force hitting set, degree ≤ 2,
  reflected uniqueness, localized bound at `H=1,3,7,11`; native
  Bose–Chowla `p=31` (brute all holes), `61`, `101`; Singer `p=13`
  (brute), `23`, `31`; foreign greedy `N=500` (brute), `2000`;
  localized `H=⌊M^{3/4}⌋` verified all holes in every family.
  Non-Sidon falsifiers: `A=[0..6]`, `x=−2` ordinary degree 5 > 2;
  reflected pairs for `2x=6` are `(0,6),(1,5),(2,4),(3,3)` — hypotheses
  cannot be dropped. ALL CHECKS PASS.
- `InsertionMatching.lean`: core-only arithmetic composition
  (`deletion_cost_bounds`, `localized_hole_bound`,
  `cheap_hole_forces_missing`, `degree_bound`, boundary/falsifier
  examples), Lean 4.33.1 `-DwarningAsError=true` exit 0, zero sorry,
  axioms ⊆ {propext, Classical.choice, Quot.sound}. Matching assembly
  (Theorem 3) and set-theoretic inputs are [proved-written] +
  brute-force, **not** formalized in Lean; labelled as such.

Replay:
    python3 -O insertion_matching_check.py
    elan run leanprover/lean4:v4.33.1 lean -DwarningAsError=true InsertionMatching.lean
