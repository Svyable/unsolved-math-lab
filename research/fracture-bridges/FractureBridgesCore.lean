/-
Fracture-bridge core (core-only Lean, no Mathlib).

Mechanism donor: the Dec 2026 supersonic-fracture claim (alphaXiv
2612.supersonic-fracture-interatomic-potential; lamm-mit v1.1 as relayed).
Theorem 6 shape used here, as *boundary data only*:
  stiffness ratios k1/k0 = 1/4, kp/k0 = 1/10, so c0/c1 = 2;
  admissible steady crack at every prescribed Mach number
  M = v/c1 in [1.949, 1.955], i.e. v/c0 in [0.9745, 0.9775];
  breaking stretch is an output, speed is prescribed;
  no speed-selection-from-load and no stability claim.

Nothing here proves Collatz or any Erdős problem.  The theorems below are
the exact finite/abstract interfaces a clone would have to instantiate:
Wiener–Hopf ahead/behind split with single tip ownership, two-speed causal
windows, first crossing of a separating cut, strict-rank descent (equality
unpaid), prescribed-speed existence ≠ selection/stability, and shell-charge
accumulation.  Clone inherits the plan, never the status.
-/

namespace FractureBridges

/-! ## 1. Wiener–Hopf split: ahead / behind, tip owned exactly once -/

/-- Supported on the ahead side `x ≥ 0` (tip included). -/
def Ahead (f : Int → Int) : Prop := ∀ x : Int, x < 0 → f x = 0

/-- Supported on the behind/wake side `x < 0` (tip excluded). -/
def Behind (f : Int → Int) : Prop := ∀ x : Int, 0 ≤ x → f x = 0

/-- Existence of the ahead/behind split of any profile. -/
theorem split_exists (f : Int → Int) :
    ∃ a b : Int → Int, Ahead a ∧ Behind b ∧ ∀ x, f x = a x + b x := by
  refine ⟨fun x => if 0 ≤ x then f x else 0,
          fun x => if x < 0 then f x else 0, ?_, ?_, ?_⟩
  · intro x hx
    simp [Int.not_le.mpr hx]
  · intro x hx
    simp [Int.not_lt.mpr hx]
  · intro x
    by_cases hx : 0 ≤ x
    · simp [hx, Int.not_lt.mpr hx]
    · have hx' : x < 0 := by omega
      simp [hx, hx']

/-- Uniqueness of the split when the tip `x = 0` is owned by exactly one side. -/
theorem split_unique {f a b a' b' : Int → Int}
    (ha : Ahead a) (hb : Behind b) (ha' : Ahead a') (hb' : Behind b')
    (h : ∀ x, f x = a x + b x) (h' : ∀ x, f x = a' x + b' x) :
    (∀ x, a x = a' x) ∧ (∀ x, b x = b' x) := by
  constructor
  · intro x
    by_cases hx : 0 ≤ x
    · have e1 := h x
      have e2 := h' x
      rw [hb x hx] at e1
      rw [hb' x hx] at e2
      omega
    · have hx' : x < 0 := by omega
      rw [ha x hx', ha' x hx']
  · intro x
    by_cases hx : 0 ≤ x
    · rw [hb x hx, hb' x hx]
    · have hx' : x < 0 := by omega
      have e1 := h x
      have e2 := h' x
      rw [ha x hx'] at e1
      rw [ha' x hx'] at e2
      omega

/-- Falsifier: if both sides may own the tip, the split is not unique.
    Double-counting the tip is exactly the failure mode to exclude in
    460 (offset 0), Sidon (spent lag), and Collatz (gate ownership). -/
theorem tip_double_ownership_not_unique :
    ∃ a b a' b' : Int → Int,
      (∀ x, (0 : Int) = a x + b x) ∧ (∀ x, (0 : Int) = a' x + b' x) ∧
      a 0 ≠ a' 0 := by
  refine ⟨fun x => if x = 0 then 1 else 0,
          fun x => if x = 0 then -1 else 0,
          fun _ => 0, fun _ => 0, ?_, ?_, by simp⟩
  · intro x
    by_cases hx : x = 0 <;> simp [hx]
  · intro x
    simp

/-! ## 2. Two sound speeds: supersonic in the wake, subsonic at the tip -/

/-- Theorem 6 window, scaled exact integers: write `m = 1000 * M` where
    `M = v / c1`.  Then `1949 ≤ m ≤ 1955` gives `1000 < m` (supersonic vs
    wake) and `9745 ≤ 5 * m ≤ 9775 < 10000`, i.e.
    `v / c0 = M / 2 ∈ [0.9745, 0.9775]` (subsonic vs tip, since `c0/c1=2`).
    Scaled-integer form avoids rational kernel reduction entirely. -/
theorem theorem6_window {m : Nat} (hlo : 1949 ≤ m) (hhi : m ≤ 1955) :
    1000 < m ∧ 9745 ≤ 5 * m ∧ 5 * m ≤ 9775 ∧ 5 * m < 10000 := by
  omega

/-- Abstract two-window form: an advance `v` strictly between the wake
    causal radius and the tip causal radius is outside the wake window
    but inside the tip window.  This is the cloneable shape: crossing a
    coarse barrier while remaining controlled by a finer scale. -/
theorem two_speed_window {rw v rt : Nat} (h1 : rw < v) (h2 : v < rt) :
    ¬ v ≤ rw ∧ v ≤ rt := ⟨Nat.not_le.mpr h1, Nat.le_of_lt h2⟩

/-- A local update of radius `r` is determined by data in `[-r, r]`. -/
def LocalUpdate (U : (Int → Bool) → Bool) (r : Nat) : Prop :=
  ∀ s t : Int → Bool, (∀ x : Int, x.natAbs ≤ r → s x = t x) → U s = U t

/-- Supersonic obstruction: if the advance `v` exceeds the causal radius
    `r`, two configurations agreeing on the whole causal window can still
    differ at the advanced tip site.  Speed alone buys no determination;
    a constitutive/bond law (extra input) is necessary. -/
theorem supersonic_tip_not_determined {r v : Nat} (h : r < v) :
    ∃ s t : Int → Bool,
      (∀ x : Int, x.natAbs ≤ r → s x = t x) ∧ s (v : Int) ≠ t (v : Int) := by
  refine ⟨fun _ => false, fun x => x = (v : Int), ?_, ?_⟩
  · intro x hx
    simp only []
    by_cases hxv : x = (v : Int)
    · subst hxv
      simp at hx
      omega
    · simp [hxv]
  · simp

/-! ## 3. First crossing of a separating cut (crack surface / paid gate) -/

/-- Reachability along edges `E`. -/
inductive Reach {α : Type} (E : α → α → Prop) : α → α → Prop
  | refl (x : α) : Reach E x x
  | step {x y z : α} : Reach E x y → E y z → Reach E x z

/-- First-rupture lemma: any path from outside `B` to inside `B` has a
    first crossing edge `u → v` with `u ∉ B`, `v ∈ B`, reachable prefix.
    Collatz reading: first entry into the paid region across the cut.
    Sidon reading: first spent lag.  460 reading: first forced offset. -/
theorem first_crossing {α : Type} {E : α → α → Prop} {B : α → Prop}
    {x y : α} (hx : ¬ B x) (hy : B y) (h : Reach E x y) :
    ∃ u v : α, Reach E x u ∧ E u v ∧ ¬ B u ∧ B v := by
  induction h with
  | refl => exact absurd hy hx
  | @step b c hab hbc ih =>
    by_cases hb : B b
    · exact ih hb
    · exact ⟨_, _, hab, hbc, hb, hy⟩

/-- Paid first crossing: if every entry edge into `B` lands at rank `< R`
    (strictly below the parent budget), the first crossing is paid.
    Equality `rank = R` is not paid; see `equality_unpaid`. -/
theorem first_crossing_paid {α : Type} {E : α → α → Prop} {B : α → Prop}
    {rank : α → Nat} {R : Nat} {x y : α}
    (hx : ¬ B x) (hy : B y) (h : Reach E x y)
    (hpaid : ∀ u v : α, ¬ B u → E u v → B v → rank v < R) :
    ∃ u v : α, Reach E x u ∧ E u v ∧ ¬ B u ∧ B v ∧ rank v < R := by
  obtain ⟨u, v, hu, huv, hnu, hv⟩ := first_crossing hx hy h
  exact ⟨u, v, hu, huv, hnu, hv, hpaid u v hnu huv hv⟩

/-- Equality is unpaid: a crossing landing exactly at the parent rank
    does not satisfy the strict paid inequality. -/
theorem equality_unpaid (R : Nat) : ¬ R < R := Nat.lt_irrefl R

/-! ## 4. Steady front = fixed point under a strict-rank license -/

/-- Iteration (core-only; Mathlib `f^[n]` notation is not available). -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

/-- Rank-descent termination: if every non-terminal step strictly lowers
    a natural rank, iteration reaches a terminal state within `rank x`
    steps.  This is the only form in which a "steady crack" clone can
    discharge Collatz-style obligations: existence of a front plus a
    strict license, not existence alone. -/
theorem reaches_terminal {α : Type} {step : α → α} {rank : α → Nat}
    {Terminal : α → Prop}
    (hdesc : ∀ x : α, ¬ Terminal x → rank (step x) < rank x) (x : α) :
    ∃ n : Nat, n ≤ rank x ∧ Terminal (iter step n x) := by
  suffices key : ∀ k : Nat, ∀ x : α, rank x ≤ k →
      ∃ n : Nat, n ≤ k ∧ Terminal (iter step n x) from
    key (rank x) x (Nat.le_refl _)
  intro k
  induction k with
  | zero =>
    intro x hx
    by_cases ht : Terminal x
    · exact ⟨0, Nat.le_refl 0, ht⟩
    · have := hdesc x ht
      omega
  | succ k ih =>
    intro x hx
    by_cases ht : Terminal x
    · exact ⟨0, Nat.zero_le _, ht⟩
    · have hlt := hdesc x ht
      obtain ⟨n, hn, hterm⟩ := ih (step x) (by omega)
      exact ⟨n + 1, by omega, hterm⟩

/-- A fixed point of the step map under the descent license is terminal:
    a genuine steady front cannot be a non-terminal fixed point. -/
theorem fixed_point_terminal {α : Type} {step : α → α} {rank : α → Nat}
    {Terminal : α → Prop}
    (hdesc : ∀ x : α, ¬ Terminal x → rank (step x) < rank x)
    {x : α} (hfix : step x = x) : Terminal x := by
  by_cases ht : Terminal x
  · exact ht
  · have := hdesc x ht
    rw [hfix] at this
    exact absurd this (Nat.lt_irrefl _)

/-- Falsifier: with equality (no strict descent) a non-terminal state
    need never reach terminal.  Sonic/equal-rank crossing buys nothing. -/
theorem equality_never_terminal {α : Type} {Terminal : α → Prop} {x : α}
    (hx : ¬ Terminal x) : ∀ n : Nat, ¬ Terminal (iter (fun y : α => y) n x) := by
  intro n
  induction n with
  | zero => exact hx
  | succ n ih => exact ih

/-- Two-rank form (the Theorem 6 shape): descent in the *fine* rank
    suffices for termination even if a *coarse* rank increases at every
    step.  Supersonic vs the wake (coarse) is compatible with subsonic
    control at the tip (fine).  Collatz clone test: find a fine rank
    that strictly drops on the 193 non-ray survivors while the coarse
    paid rank may rise; coarse-only arguments cannot see it. -/
theorem fine_rank_descent_suffices {α : Type} {step : α → α}
    {coarse fine : α → Nat} {Terminal : α → Prop}
    (_hcoarse : ∀ x : α, ¬ Terminal x → coarse x < coarse (step x))
    (hfine : ∀ x : α, ¬ Terminal x → fine (step x) < fine x) (x : α) :
    ∃ n : Nat, n ≤ fine x ∧ Terminal (iter step n x) :=
  reaches_terminal hfine x

/-! ## 5. Prescribed speed ≠ selection, ≠ stability -/

/-- Countermodel: solutions exist at every prescribed speed in a window,
    yet some load (breaking stretch) admits no speed, and the stretch is
    not unique.  Theorem 6 prescribes speed and outputs stretch; it does
    not select speed from load.  Any Erdős/Collatz clone must state which
    variable is prescribed and which is output. -/
theorem prescribed_speed_not_selection :
    ∃ Sol : Nat → Nat → Prop,
      (∀ v : Nat, 2 ≤ v → v ≤ 3 → ∃ r : Nat, Sol v r) ∧
      (¬ ∃ v : Nat, Sol v 2) ∧
      (∃ v r₁ r₂ : Nat, Sol v r₁ ∧ Sol v r₂ ∧ r₁ ≠ r₂) := by
  refine ⟨fun _ r => r ≤ 1, ?_, ?_, ⟨2, 0, 1, by omega, by omega, by omega⟩⟩
  · intro v _ _
    exact ⟨0, by omega⟩
  · rintro ⟨v, hv⟩
    omega

/-- Countermodel: a fixed point exists but is unstable — perturbations
    double each step and are unbounded.  Steady existence (fixed-point
    theory) does not imply stability/selection. -/
theorem fixed_point_not_stable :
    ∃ step : Nat → Nat, step 0 = 0 ∧
      ∀ n : Nat, iter step n 1 = 2 ^ n := by
  refine ⟨fun x => 2 * x, rfl, ?_⟩
  have key : ∀ n x : Nat, iter (fun y : Nat => 2 * y) n x = 2 ^ n * x := by
    intro n
    induction n with
    | zero => intro x; simp [iter]
    | succ n ih =>
      intro x
      show iter (fun y : Nat => 2 * y) n (2 * x) = 2 ^ (n + 1) * x
      rw [ih, Nat.pow_succ, Nat.mul_assoc]
  intro n
  rw [key n 1, Nat.mul_one]

/-! ## 6. Shell charge accumulation (460 interface) -/

/-- Sum of the first `m` shell charges. -/
def shellSum (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => shellSum c m + c m

/-- If every one of `m` shells carries charge at least `t`, total charge
    is at least `m * t`.  460 reading: a uniform per-shell lower bound
    on the *same* endpoint `n` (joint lower+deep) accumulates to
    divergence; per-shell bounds on different endpoints do not instantiate
    this lemma.  Sidon reading: uniform per-scale defect accumulates. -/
theorem shellSum_ge (c : Nat → Nat) (t : Nat) :
    ∀ m : Nat, (∀ i : Nat, i < m → t ≤ c i) → m * t ≤ shellSum c m := by
  intro m
  induction m with
  | zero => intro _; simp [shellSum]
  | succ m ih =>
    intro h
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    have h3 : (m + 1) * t = m * t + t := Nat.succ_mul m t
    unfold shellSum
    omega

/-- Boundary control: zero per-shell charge accumulates to nothing;
    the uniform positive shell bound is load-bearing. -/
theorem shellSum_zero (m : Nat) : shellSum (fun _ => 0) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => unfold shellSum; rw [ih]

/-! ## 7. Spent-bond ownership (Sidon interface) -/

/-- If each bond/lag has a single owner (a function), two rupture events
    claiming the same bond have the same owner.  When ownership is not a
    function — Sidon insertion conflicts — this lemma does not apply and
    a matching correction (`cost = conflicts - matching + ε`) is owed. -/
theorem same_bond_same_owner {Event Bond Owner : Type}
    (bondOf : Event → Bond) (ownerOf : Bond → Owner)
    {e₁ e₂ : Event} (h : bondOf e₁ = bondOf e₂) :
    ownerOf (bondOf e₁) = ownerOf (bondOf e₂) := by rw [h]

end FractureBridges

#print axioms FractureBridges.split_exists
#print axioms FractureBridges.split_unique
#print axioms FractureBridges.tip_double_ownership_not_unique
#print axioms FractureBridges.theorem6_window
#print axioms FractureBridges.two_speed_window
#print axioms FractureBridges.supersonic_tip_not_determined
#print axioms FractureBridges.first_crossing
#print axioms FractureBridges.first_crossing_paid
#print axioms FractureBridges.reaches_terminal
#print axioms FractureBridges.fixed_point_terminal
#print axioms FractureBridges.fine_rank_descent_suffices
#print axioms FractureBridges.prescribed_speed_not_selection
#print axioms FractureBridges.fixed_point_not_stable
#print axioms FractureBridges.shellSum_ge
#print axioms FractureBridges.same_bond_same_owner
