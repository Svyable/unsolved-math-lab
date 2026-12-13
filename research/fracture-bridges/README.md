# Fracture bridges — Wiener–Hopf / fixed-point front as a cloneable certificate

**Label: mechanism donor + PURE abstract Lean core. No Collatz or Erdős
problem is solved, reduced, or claimed here. Clone inherits the plan,
never the status.**

## Source and exact scope (do not overclaim)

- Source: alphaXiv `2612.supersonic-fracture-interatomic-potential`
  (lamm-mit v1.1 as relayed Dec 12, 2026), a 1D nearest-neighbor chain,
  bilinear force law, substrate springs snapping irreversibly.
  Not a general theorem about cracks in real materials.
- **Theorem 6 boundary data:** stiffness ratios `k1/k0 = 1/4`,
  `kp/k0 = 1/10`, hence `c0/c1 = 2` (`c1` = sound speed in the compliant
  wake, `c0` = higher sound speed of stiff tip bonds). Admissible steady
  crack at every **prescribed** Mach number `M = v/c1 ∈ [1.949, 1.955]`,
  i.e. `v/c0 ∈ [0.9745, 0.9775]` — supersonic vs the wake, subsonic vs
  the tip. Arbitrary positive material scale parameters.
- **Breaking stretch is an output; speed is prescribed.** The theorem
  does not predict speed from a given load, the interval is not the full
  supersonic range, and there is **no stability/selection claim**.
- Harmonic-chain Wiener–Hopf part: existence/uniqueness for speeds in
  `[c/2, c)`, Liouville uniqueness, radiated-energy identity. The
  bilinear law adds a second switch point behind the tip, found by a
  phase bracket + intermediate-value argument.
- Formal library claim (4,489 theorems, no sorry, standard axioms) is
  the source's; **not independently replayed in this PR**.

The transferable shape is therefore not "outrun the barrier." It is:
**two scales, a front strictly between them, tip owned exactly once,
prescribed variable vs output variable kept apart, and a strict license
at the fine scale.** Every clone below is graded against that shape.

## Lean core (this PR)

`FractureBridgesCore.lean` — core-only Lean 4.36.0, no Mathlib,
`-DwarningAsError=true` exit 0, zero sorry, `#print axioms` standard
three only (`propext`, `Classical.choice`, `Quot.sound`; several
theorems use fewer/none).

| Theorem | Exact content | Clone job |
|---|---|---|
| `split_exists`, `split_unique` | Ahead (`x≥0`) / behind (`x<0`) split exists and is unique | Wiener–Hopf interface |
| `tip_double_ownership_not_unique` | Falsifier: both sides owning tip ⇒ non-unique | offset 0 / spent lag / gate ownership |
| `theorem6_window` | Scaled: `1949≤m≤1955 ⇒ 1000<m ∧ 9745≤5m≤9775<10000` | two-speed window arithmetic |
| `two_speed_window` | `rw<v<rt ⇒ v` outside wake window, inside tip window | coarse crossing, fine control |
| `supersonic_tip_not_determined` | Advance > causal radius ⇒ tip data not determined by cone | constitutive law is extra input |
| `first_crossing`, `first_crossing_paid` | First entry edge across a cut; paid if entry rank `< R` strict | crack surface / paid gate / first forced offset |
| `equality_unpaid`, `equality_never_terminal` | Equality rank buys nothing | sonic barrier = equal-rank crossing |
| `reaches_terminal`, `fixed_point_terminal` | Strict rank descent ⇒ terminal within `rank` steps; fixed point ⇒ terminal | steady front + license |
| `fine_rank_descent_suffices` | Fine rank drops, coarse rank may rise every step, still terminates | **the Theorem 6 clone test** |
| `prescribed_speed_not_selection` | Countermodel: prescribed-speed existence ⇏ load selection/uniqueness | quantifier discipline |
| `fixed_point_not_stable` | Countermodel: fixed point exists, perturbations double | existence ⇏ stability |
| `shellSum_ge`, `shellSum_zero` | Uniform per-shell charge accumulates; zero charge does not | 460 joint shells / Sidon per-scale defect |
| `same_bond_same_owner` | Functional ownership ⇒ same bond, same owner | spent-lag interface; matching owed otherwise |

Checker: `check_fracture_bridges.py` — positive, falsifier, and boundary
controls (window edges, sonic boundaries, double tip ownership, causal
boundary `v=r` vs `v=r+1`, no-entry path, equality rank, zero shells).
PASS under `python3` and `python3 -O`.

## Bridge matrix

| Front | Ahead / behind | Tip (owned once) | Coarse scale (wake) | Fine scale (tip) | Flip lemma (promotion test) | Kill condition |
|---|---|---|---|---|---|---|
| **Collatz** | paid region / survivors | first paid gate | coarse paid rank (ray license, ceiling 29/222) | new fine rank on 193 non-ray survivors | fine rank strictly drops on every non-ray survivor step while coarse rank may rise (`fine_rank_descent_suffices` instantiation) | fine rank is a relabeling of coarse rank, or drops only on a density/average set |
| **Erdős 460** | deep-rough offsets / lower offsets, same `n` | offset 0 anchored | primorial suppression (whole stretches empty) | joint lower+deep charge per shell, same endpoint | uniform per-shell joint charge `≥ c/k` on the same `n` (`shellSum_ge` instantiation) | shell bound holds only on different endpoints per shell, or only in mean (normal order ≠ every-`n`) |
| **Sidon #30** | endpoint clusters / middle | spent lag (each distance once) | translation-invariant lag budget (blind, homometric falsifier) | anchored-window location budget | independent cheap-hole/swap or direct anchored excess bound | ownership not functional and matching correction unpaid; demand derived from the D-gap it should prove (circular) |
| **Erdős 517** | section front / anti-decay tail | first section crossing | Fejér (finite-order) regime | liminf section bound, `ρ^J` sharp | anti-decay kill: growth price cannot be shared across owners | bound needs `J`-free constant that the sharp example refutes |
| **Erdős 650** | good elements / thirds collapse | Hall-deficient set | `√(6m)` matching bound | `f₃(10)` obstruction shape | real-offset AP bound or saturation obstruction at `m=10` | counting bound saturates with a realizable configuration |

## What fracture does *not* give (exact walls)

1. **No barrier breaking for free.** Theorem 6 is subsonic at the tip
   scale. A Collatz clone that merely crosses the separating cut at
   equal/higher rank is `equality_unpaid`, not supersonic.
2. **No selection.** Prescribed-speed existence does not select speed
   from load (`prescribed_speed_not_selection`). Clones must declare
   prescribed vs output variables; swapping them is a new theorem.
3. **No stability.** Fixed-point existence does not imply stability
   (`fixed_point_not_stable`). Steady-front clones need a separate
   stability/descent license.
4. **No determination beyond the cone.** Advance past the causal radius
   needs constitutive input (`supersonic_tip_not_determined`): in
   460 that input is arithmetic incidence equidistribution; in Sidon
   it is location data the lag multiset drops; in Collatz it is a
   genuinely new rank-paid edge.
5. **No status transfer.** The source library's verification status,
   whatever independent replay shows, contributes exactly zero to any
   clone's status.

## Landing map (tractable repos, next flips)

- `Svyable/collatz`: instantiate `fine_rank_descent_suffices` — search
  for a fine rank on non-ray survivors (two-scale rank: coarse paid
  rank + correction term that drops when coarse rises). Falsifier first:
  any survivor cycle in the fine rank kills the candidate.
- `Svyable/erdos-460`: instantiate `shellSum_ge` at the joint
  lower+deep shell charge; the same-`n` hypothesis is the whole gate.
- `Svyable/erdos-30`: instantiate `split_unique` + `same_bond_same_owner`
  for endpoint/middle lag ownership; matching correction is the owed term.
- This repo: keep the abstract certificate; promote a row only when a
  front instantiates it with its own Lean proof at exact head.

## QA record

- Lean: `lean -DwarningAsError=true FractureBridgesCore.lean` exit 0,
  core-only 4.36.0, axioms printed in-file (standard three max).
- Checker: `python3 check_fracture_bridges.py` and `python3 -O …` PASS.
- Independent re-derivation: window arithmetic `1.949/2=0.9745`,
  `1.955/2=0.9775` checked in checker with exact `Fraction`s.
- Not done: independent replay of the source fracture library;
  no front instantiation yet. Both labeled, neither claimed.
