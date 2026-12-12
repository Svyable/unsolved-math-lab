# Bridge everything toward unconditional resolution
2026-12-11 22:25 CST. Sven: bridge everything. Labels: PURE = Lean
exit 0, standard axioms, zero sorry. WRITTEN / COMPUTATIONAL /
CONDITIONAL / OPEN exact. Clone inherits plan, never status.
No unconditional resolution claimed in this note.

## The spine (one shape, seven fronts)

Charge = budget + excess, pointwise:
`sum_a H_a <= T * sum_a b_a + sum_a (H_a - T*b_a)_+`
PURE: `UniversalBridgeCore.lean:charge_le_budget_add_excess`
(core-only 4.36.0, exit 0, axioms [propext, Classical.choice,
Quot.sound]; checker PASS python3 and -O).
Corollaries PURE: budget forced by large charge + small excess;
dichotomy — small budget + large charge forces large excess
(no third hiding place); certificate lower bound f=c+q;
density != pointwise (altSeq); owner location matters
(anchored weighted sum not determined by charge multiset).

Every front's flip lemma is a bound on excess, or a construction
making excess large cheaply:
- 460: excess sum_a(H_a - sqrt(log Y)/a)_+ = o(log Y) [OPEN]
  vs bounded middle forcing excess large [dichotomy PURE].
  APR = charge-side bound beyond BV [OPEN, PR50]; collision
  with bounded middle [PURE, PR53]. Y13/Y37 kill constant-1.
- Sidon30 Joint2: excess of anchored J(A,S,W) over naive |S|W
  at profile demand [OPEN]; translation-invariant excess = 0
  is the killed blind class; homometric 3!=2 location witness.
- Collatz: excess = unpaid rank over parent budget, strict
  (equal rank unpaid); license = one genuinely new paid edge
  crossing old cut [OPEN]; StepOn 49/49, R_newFin recursion PURE.
- 153: certificate split f = c + Q, Q>=0 PSD/Gershgorin
  [WRITTEN+replay; Lean core PR38]; flip = reflected checker
  + window-stability reduction. Soonest unconditional variant.
- 517: liminf-ratio excess over threshold 1 [OPEN main];
  Fejer variant unconditional PURE; finite-fiber anti-decay
  interface merged PR36.
- 257: Green-Tao import + moment/Ramsey/CRT assembly excess
  [WRITTEN claim audit-clean, Lean core PURE, PR88 draft].
- 1201: quantifier excess — density/liminf reading claimed
  formalized (Palomar 2026-12-12-000012, not ours), natural
  density reading open per Tao. Lesson imported to 460 APR:
  averaged input never closes pointwise target [PURE altSeq].

## Ranked flips (leverage, not rows)
1. 153 reflected checker + stability: soonest full unconditional
   exact-variant closure, no deep external input.
2. 460 excess lemma / APR P3-N2 gate: flips flagship either way.
3. Sidon anchored PSD certificate promotion test vs naive |S|W.
4. Collatz uniform license/clock rule crossing old cut strict.
5. 517 liminf ratio > 1 + section bound, or anti-decay model.
6. 257 Green-Tao pinning + assembly (import-heavy).

## Kill list (mechanisms, not instances)
Constant-1 owner transfer (Y37); per-owner H_a<=1/a (Y13);
translation-invariant quadratic Sidon tests; endpoint-only
Joint2; symmetric-kernel finer grids below 2sqrt2/3; finite
orbit-only Collatz shrink templates near tau; density/average/
limsup/proper-only/untruncated substitutes for 460 pointwise;
881 k12 novelty (Yan); registry rows as novelty.

## QA
Lean first principles committed before prose; positive/falsifier/
boundary controls; independent replay; exact-head CI only;
corrections same turn. Finite evidence never dressed uniform.

## Child cores (all independently replayed by coordinator, 4.36.0)
- 460 ExcessBridge.lean PURE axioms [propext, Quot.sound]:
  total <= nT+excess, forcing strict, exists_owner_excess_gt
  (excess has an address), owner_dichotomy, saturated equality.
  Bridge B1-B3: Exc = o(logY) + escape excess modulo APR-sum
  [OPEN beyond BV]; flip = Escape Excess Lemma. Checker
  2,470,914 checks PASS (python3; -O same code path explicit raises).
- Sidon153 Anchored153.lean PURE axioms subset standard:
  naive budget, quadratic charge, strict partial-window,
  Gram PSD shadow, anchored two-charge < naive. Promotion (P):
  D_N^2 >= (1+delta) W_N (B_N + sum_{s!=t} v_s v_t) uniform delta,
  position-dependent v; OPEN deriving D_N,B_N from Joint1.
  Checker PASS python3/-O, 11,760 exhaustive anchored pairs,
  homometric 3!=2.
- Quantifier QuantifierBridge.lean PURE (4.36 deprecation fix
  if_pos/if_neg -> ite_eq_left/right by coordinator QA, exit 0):
  descent_closes strict owner export; sharpness nonstrict vacuous,
  somewhere != everywhere, aggregate != pointwise, spikes+zeros.
  Collatz/517/257/1201 crossed-vs-owed table in quantifier/BRIDGE.md.
  Checker PASS python3/-O.
- Universal core PURE exit 0 (above). No sorry in any Lean file.
