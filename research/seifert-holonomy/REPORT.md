# Seifert holonomy candidate: double-cover sign vs bend parity

Follow-up to PR #84 (merged): checkerboard remembers bend count mod 4,
`B² = -I`, bend ≠ quarter-turn. Candidate repaired bridge was:
Seifert double-cover sign `λ ↦ -λ` ↔ bend-parity sign, exceptional
`(2,3,5)` fiber fractions ↔ anyonic `α`. This note cooks that
candidate into an exact lemma, a Lean-certified algebraic core, and an
exact computation — and finds the obstruction that shapes the next step.

**Verdict: the sign match is exact at the central-element level, and
the exceptional fractions are `1/4, 1/6, 1/10` — but they are local
cyclic shadows of one `α = 1/2`, not a global anyonic character.
`I*` is perfect, so no homomorphism `I* → U(1)` can carry these
phases; any bridge must live at representation (spinor) level, not
scalar-phase level. Born / superposition / Bell: untouched, open.**

Labels: classical Seifert/binary-icosahedral input cited, not
formalized; algebraic consequences Lean-certified
(`SeifertHolonomy.lean`, core-only Lean v4.35.0-rc2, exit 0,
`seifert_fractional_lifts` depends only on `propext`, phase theorems
axiom-free); concrete group/phase identities exact computation
(`replay.py`, 24/24, no floats). Clone inherits plan, never status.

## 1. Classical input, pinned (cited, not proved here)

Poincaré sphere `S³/I*`, `I*` binary icosahedral, order 120, center
`{±1}`; quotient identifies `λ ~ -λ`, vector observables descend,
spinor coordinate flips. Seifert fibered over orbifold `S²(2,3,5)`,
normalized symbol `{-1; (o1,0); (2,1), (3,1), (5,1)}` — equivalently
`M((2,-1),(3,1),(5,1))` after absorbing `b` into the first pair —
Euler number

```
e = -1 + 1/2 + 1/3 + 1/5 = 1/30 = 1/(2·3·5).        [replay, Lean]
```

Standard Seifert presentation (base orientable, `h` = regular fiber
class, central): `q_j^{a_j} h^{β_j} = 1`, `q_1 q_2 q_3 = h^b`.
Here `b = -1`, all `β_j = 1`, so

```
q_1² = q_2³ = q_3⁵ = h⁻¹,     q_1 q_2 q_3 = h⁻¹.
```

In `I*`, `h = -1`, hence `h⁻¹ = h`, `h² = 1`, `h ≠ 1`, giving the
binary presentation `⟨r,s,t | r² = s³ = t⁵ = rst = h⟩` with
`r = q_1, s = q_2, t = q_3`. The two classical presentations agree
exactly, including the product relation. Sources: Seifert fiber
space presentation and binary icosahedral presentation / generators
(see References); `M((2,-1),(3,1),(5,1))` form in Caudell.

**`β` parity is the whole sign question.** `q_j^{a_j} = h^{-β_j}` and
`h² = 1`, so the exceptional lift hits the sign sheet iff `β_j` is
odd; even `β_j` would close at `+1` and kill the candidate. Here all
three `β_j = 1` are odd. (Lean: `beta_parity`, `euler_number`.)

## 2. Exact lemma (Lean-certified from the relations)

> **Lemma.** In any monoid with central sign `h` (`h² = 1`, `h ≠ 1`,
> `h` commuting with `r,s,t`) satisfying `r² = s³ = t⁵ = h` and
> `s ≠ h`, `t ≠ h`: doubling closes (`r⁴ = s⁶ = t¹⁰ = 1`), halfway
> is the sign (`r², s³, t⁵ ≠ 1`, also `s², t² ≠ 1`), and flipping
> the lift destroys the relation at odd exponents but not at `2`:
> `(hs)³ = 1`, `(ht)⁵ = 1`, `(hr)² = h`.

Lean: `seifert_fractional_lifts`, hypotheses exactly as stated,
core-only, axioms `[propext]`. Mechanism is
`(hx)^p = h^p x^p` for central `h` (`pw_mul_comm`): odd `p` gives
`h·h = 1`, even `p = 2` gives `1·h = h`.

Reading: generic/regular fiber class is `h` itself — one circuit of
the regular fiber in the quotient lifts to `λ ↦ -λ` on the double
cover. That is the exact match to two bends, `B² = -I` (PR #84):
**regular fiber ↔ bend pair, both are the remembered sign.**
Exceptional generators are fractional roots of that sign:
`r` is a square root of `h` (order 4, like one bend), `s` a cube
root (order 6), `t` a fifth root (order 10). In the quotient by
`{±1}` they have orders `2, 3, 5` — the orbifold cone points.
Computation verifies all of this in the concrete quaternion group:
generators `s = (1+i+j+k)/2`, `t = (φ + φ⁻¹i + j)/2`, `r = st`
(exact over `Z[√5]`), group order 120, center `{±1}`, element orders
`{1:1, 2:1, 3:20, 4:30, 5:24, 6:20, 10:24}`, unique order-2 element
`h`. (Replay checks 1–11.)

Sign-flip asymmetry matters for the dictionary: at `p = 3, 5` the
Seifert relation *selects* which lift (`x` vs `-x`) is the geometric
generator — the other lift closes at `+1`. At `p = 2` both lifts
square to `h`, exactly as both checkerboard bends are the same
operator with no orientation sign (PR #84). The bend's lack of
orientation sign is the `p = 2` shadow of this asymmetry, not an
extra mystery. (Lean: `phase_sign_flip`; replay check 8.)

## 3. Exceptional fractions vs anyonic α

Cyclic phase shadow of `ζ_{2p} = exp(iπ/p)`: `ζ_{2p}^p = -1`, exact
order `2p`, `ζ_{2p}²` of order `p` (Lean `phase_orders`; replay
cyclotomic checks in `Z[x]/Φ_{2p}`, `p = 2,3,5`). Phase as fraction
of a full turn: `1/(2p) = 1/4, 1/6, 1/10`.

Two readings, only one survives:

- **Same `α`, different angle (kept).** `exp(iαθ_p)` with loop angle
  `θ_p = 2π/p` and `α = 1/2` gives fraction `(1/2)(1/p) = 1/(2p)`
  for every `p`. The bend is the `p = 2` case: `θ = π`, phase `i`,
  fraction `1/4`. No new `α_p` is produced or needed; the fraction
  comes from the exceptional angle. This is spinor half-angle
  bookkeeping, consistent with PR #84 — explained, not derived from
  counting.
- **Global anyonic character (killed).** A scalar phase assignment
  to all loops respecting composition is a homomorphism
  `I* → U(1)`. But `I*` is perfect: computation shows every one of
  the 120 elements is a commutator, derived subgroup = `I*`, so the
  only such homomorphism is trivial and cannot send `h ↦ -1`.
  Shadow check: local fractions sum to
  `1/4 + 1/6 + 1/10 = 31/60 ≠ 1/2 (mod 1)`, so they cannot be
  restrictions of one character sending `rst = h` to `-1`
  (Lean `phase_sum_not_sign`; replay checks 12, 23).

So the exceptional fractions are **local** characters of the cyclic
subgroups `⟨r⟩, ⟨s⟩, ⟨t⟩` (eigenvalue shadows in the 2-dimensional
spinor representation), and they provably do not glue to a global
scalar `α`. Any exact bridge must assign *operators/states*, not
phases: e.g. bend operator `B = iσ_x` (eigenvalues `±i`, the `p = 2`
shadow) and `r, s, t` acting in `SU(2)`. That is a representation-
level dictionary or nothing.

## 4. Spec: what a promotion would have to prove

Candidate dictionary, stated so it can fail: a map from checkerboard
path/winding classes to `I*` (or its spinor representation) with

1. one bend ↦ an order-4 element squaring to `h` (the `r` class);
2. two bends / regular Seifert fiber ↦ `h`; four bends ↦ `1`;
3. exceptional loops ↦ `s, t` classes with `s³ = t⁵ = h`, lifts
   selected as in §2 (not post-hoc sign choices);
4. composition of paths ↦ multiplication, respecting `rst = h`;
5. `β_j` odd derived from the frame/section geometry, no `α`
   inserted by hand.

**Promotion test:** derive 1–5 from the frame geometry and the
checkerboard dynamics alone. **Falsifiers:** regular fiber class
`= +1` in the relevant quotient; any `β_j` even for the geometric
section; dictionary forced to be a scalar character (killed in §3);
or bend class landing outside the order-4 conjugacy class. None of
1–5 is proved here; §1–§3 certify only the algebraic target and the
scalar-phase obstruction.

## 5. Before Born — open labels, unchanged

1. **Superposition:** representation-level amplitudes must add in a
   vector space; neither bend phase nor `I*` action alone gives a
   Hilbert space of paths. OPEN.
2. **Inner product / Born:** `|amplitude|²` is not forced by the
   sign, the fractions, or perfectness. OPEN — nothing here touches
   Born.
3. **α selection:** `α = 1/2` is now pinned as the *only* value
   compatible with all three exceptional fractions under the
   half-angle reading, but that reading assumes the spinor
   representation; deriving it from checkerboard counting is OPEN.
4. **Entanglement/Bell:** single-particle / single-group data, no
   joint state. OPEN.
5. **Scales/anisotropy:** `εm, a, τ, ħ`, diagonal cap. Untouched.

## Kill / keep ledger

- KILLED: global scalar anyonic character `I* → U(1)` carrying
  `1/4, 1/6, 1/10` (perfectness + `31/60 ≠ 1/2`).
- KILLED (PR #84, unchanged): bend ↔ quarter-turn.
- KEPT (exact, Lean + computation): `r² = s³ = t⁵ = rst = h`,
  `h² = 1 ≠ h`; orders `4, 6, 10`; quotient orders `2, 3, 5`;
  sign-flip asymmetry odd vs `p = 2`; `β` odd ⇔ sign sheet;
  Euler `1/30`; center `{±1}`; derived subgroup `= I*`.
- CANDIDATE (spec §4, unproved): representation-level dictionary
  bend ↔ `r`-class, regular fiber ↔ bend pair `= h`, exceptional
  loops ↔ `s, t`. One lemma, then stop before Born.

## Replay

```
python3 replay.py        # 24/24 exact checks, exit 0, no floats
lean SeifertHolonomy.lean  # core-only v4.35.0-rc2, exit 0
                           # seifert_fractional_lifts: axioms [propext]
                           # phase theorems: no axioms
```

## References

- Seifert fiber space, fundamental-group presentation
  `q_j^{a_j} h^{b_j} = 1`, `q_1…q_r = h^b`:
  https://en.wikipedia.org/wiki/Seifert_fiber_space
- Binary icosahedral group, presentation
  `⟨r,s,t | r² = s³ = t⁵ = rst⟩`, generators
  `s = (1+i+j+k)/2`, `t = (φ + φ⁻¹i + j)/2`, center `{±1}`:
  https://en.wikipedia.org/wiki/Binary_icosahedral_group
- Poincaré sphere as `M((2,-1),(3,1),(5,1))`, regular fiber:
  https://arxiv.org/pdf/2101.01256
- PR #84, holonomy state audit (bend count mod 4, `B² = -I`):
  `research/holonomy-state-audit/REPORT.md` in this repo.
