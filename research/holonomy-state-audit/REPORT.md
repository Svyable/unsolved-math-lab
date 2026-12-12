# First holonomy test: quarter-turn inverse vs two checkerboard bends

Sven, Dec 11 2026 20:41 CST: *"a quarter-turn followed by its inverse gives
+1. Two checkerboard bends, after stripping their magnitude, give i² = −1.
So if we identify those bends with inverse turns, the bridge fails. We'd
need to identify what extra state or loop the checkerboard remembers before
asking about Born."*

Verdict: **Sven's test is exact, and it kills the naive identification.
The extra state is identifiable: the checkerboard remembers bend count
mod 4 — equivalently a lift of the direction-flip Z/2 to Z/4, the sheet
of the spinor double cover. The bend is a half-turn of velocity, not a
quarter-turn; its weight i is the spinor half-angle of π. Repaired bridge
candidate: bend lift ↔ spinor sign λ → −λ on the Seifert/double-cover
side, not bend ↔ quarter-turn. Born remains untouched.**

Labels: exact operator algebra, now Lean-certified core (`Holonomy.lean`,
core-only Lean v4.35.0-rc2, exit 0, zero axioms — stronger than standard:
`bend_pair_ne_turn_inverse_pair`, `B_pow_four`, `State.bend_bend_ne`,
`State.bend_four` all axiom-free) plus replay.py 13/13 / written audit.
No Born, superposition, or Bell derivation.

## 1. The two computations, pinned

Quarter-turn in a plane (Poincaré side: rotation in the X₁,X₂ frame plane,
E + icB = A e^{iτ}(X₁ − iX₂)):

```
J = [[0,-1],[1,0]],   J² = -I,   J⁻¹ = -J,   J·J⁻¹ = +I.
```

Checkerboard bend (Feynman checkerboard: reversal of velocity ±c, weight
iεm per bend; strip magnitude εm):

```
B = i·σₓ = [[0,i],[i,0]],   B² = -I,   B⁻¹ = -B ≠ B,   order(B) = 4.
```

Both square to −I, which is what made the identification tempting. But
the *pairing* differs: a turn and its inverse cancel (+I); two bends do
not (−I). Worse for the identification, the two bends are **the same
operator** — the mass insertion m·ψ̄ψ couples left/right chirality
symmetrically and carries no orientation sign — while J ≠ J⁻¹ precisely
because turns do carry one. There is no assignment bend₁ ↦ J,
bend₂ ↦ J⁻¹ consistent with bend₁ = bend₂. **Bridge as stated: killed,
by Sven's test, exactly.**

## 2. What the checkerboard remembers

Direction alone is a Z/2 state: velocity +c or −c, flipped by each bend.
Two bends restore direction. If direction were the whole state, two bends
would be identity. They are −I. So the state is strictly larger:

```
state = (direction ∈ Z/2, phase exponent ∈ Z/4)
bend:  (d, p) ↦ (-d, p+1)        [weight i per bend]
reachable from (+,0):  (+,0) → (-,1) → (+,2) → (-,3) → (+,0)
```

Four reachable states, cyclic of order 4. The projection to direction
forgets exactly the sign: (+,0) and (+,2) have identical direction and
opposite amplitude. **The extra memory is bend count mod 4 — a lift of
the involution "flip direction" from Z/2 to Z/4.** An involution lifted
to a double cover need not be an involution; here its lift has order 4,
kernel {±I}. That kernel is the whole content of the −1.

Geometrically: a bend reverses velocity, a rotation by π of the velocity
vector, not π/2. Spinor lift of rotation by θ is exp(iθ/2); θ = π gives
exp(iπ/2) = i — the bend weight. Two bends = rotation by 2π, spinor
sign −1. The quarter-turn was the wrong angle: spinor lift of π/2 is
exp(iπ/4) = ζ₈, and ζ₈² = i (replay check 11). So one bend equals *two*
quarter-turns in spinor phase, and inverse quarter-turns cancel in every
representation, vector or spinor. No contradiction remains once the angle
is corrected — but also no free lunch: the i is now explained as
half-angle of a reversal, i.e. standard spinor geometry, not derived
from counting.

## 3. Repaired bridge candidate (plan inherits, status does not)

Poincaré side has the same double-cover memory, in λ itself: the quotient
S³/I* identifies λ ~ −λ (since −1 ∈ I*), the frame Xₐ and field E, B
descend (+1 under the identification), but the spinor coordinate λ flips
sign. Vector observables forget the sheet; λ remembers it. Checkerboard
direction forgets the sheet; bend parity remembers it.

Candidate exact lemma (next flip, not proved here): *the Seifert-fiber
flow λ ↦ λe^{se₃/R} closing at s = πR in the quotient lifts to the
double cover with sign −1, matching B² = −I; exceptional fibers (2,3,5)
give fractional lifts to compare against the anyonic α family.*
Promotion test: compute the lift sign/fractions from the frame geometry
alone, no α inserted. Falsifier: lift closes at +1 on the generic fiber,
or exceptional fractions mismatch every α the checkerboard side can
produce without postulating it.

## 4. Before Born — what is still missing

Identifying the remembered state (Z/4 lift / double-cover sheet) is
necessary and now done at operator level. It is not sufficient for QM:

1. **Superposition:** amplitudes over paths must *add* in a vector space;
   bend-count phase is a weight per path, not yet a Hilbert space.
2. **Inner product / Born:** |amplitude|² as probability is postulated in
   checkerboard-as-QM; nothing in the Z/4 memory forces the square.
3. **α selection:** winding family exp(iαΘ) still needs α = 1/2 derived,
   not chosen; the half-angle argument assumes spinor representation.
4. **Entanglement/Bell:** single-particle path memory gives no joint
   state; local list models cap CHSH at ±2 (prior audit).
5. **Scales/anisotropy:** εm, a, τ, ħ and the 0.707c diagonal cap are
   untouched by this test.

## Kill / keep ledger

- KILLED: bend ↔ quarter-turn, bend pair ↔ turn/inverse pair.
- KEPT (exact): B² = −I, order 4, Z/4 lift of direction flip, bend =
  π-reversal with spinor half-angle i, ζ₈² = i.
- CANDIDATE: Seifert double-cover sign ↔ bend-parity sign; exceptional
  fiber fractions ↔ anyonic α. One lemma, then stop before Born.

## Lean certification (Dec 11 20:44 CST, Sven: "Lean it up")

`Holonomy.lean` formalizes, core-only (Gaussian integers as pairs, 2×2
matrices, explicit four-phase state): `J * (-J) = I`, `J² = -I`,
`B² = -I`, `B * (-B) = I`, `-B ≠ B`, `B * B ≠ J * (-J)` (naive bridge
killed), order of `B` exactly 4, amplitude `i^p` with two bends negating
it, direction restored by two bends while state is not, four bends
restoring full state, four distinct reachable states. Build: Lean
v4.35.0-rc2 exit 0, `#print axioms` — no axioms at all. The Seifert
double-cover candidate lemma and everything before Born remain open /
written only; clone inherits plan, never status.
