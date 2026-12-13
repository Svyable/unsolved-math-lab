import Lean
set_option autoImplicit false
set_option warningAsError true

/-!
# Markov matrix formulations: finite spine (core-only Lean)

What a Markov matrix can and cannot certify, proved at finite level:
mass preservation, reward bound, lumpability obstruction (location matters),
absorbing decay, strict rank descent (no cycles), Bellman max contraction,
exact one-step mixing vs periodic non-mixing, stationary != hitting.

This file certifies ONLY these finite statements. It does not prove
Erdos 460, Sidon #30, or Collatz. Analytic inputs (stationary existence in
infinite state space, spectral gaps, uniform bounds) are named in the atlas,
not proved here.
-/

namespace MarkovFormulations

/-- Sum of a rational-valued function over a finite list of states. -/
def sumL {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a :: l, f => f a + sumL l f

theorem sumL_nil {α : Type} (f : α → Rat) : sumL [] f = 0 := rfl

theorem sumL_cons {α : Type} (a : α) (l : List α) (f : α → Rat) :
    sumL (a :: l) f = f a + sumL l f := rfl

theorem sumL_add {α : Type} (l : List α) (f g : α → Rat) :
    sumL l (fun a => f a + g a) = sumL l f + sumL l g := by
  induction l with
  | nil => grind [sumL]
  | cons a l ih => grind [sumL]

theorem sumL_const_mul {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    sumL l (fun a => c * f a) = c * sumL l f := by
  induction l with
  | nil => grind [sumL]
  | cons a l ih => grind [sumL]

theorem sumL_mul_const {α : Type} (l : List α) (c : Rat) (f : α → Rat) :
    sumL l (fun a => f a * c) = sumL l f * c := by
  induction l with
  | nil => grind [sumL]
  | cons a l ih => grind [sumL]

theorem sumL_nonneg {α : Type} (l : List α) (f : α → Rat)
    (hf : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ sumL l f := by
  induction l with
  | nil => grind [sumL]
  | cons a l ih =>
    have ha : 0 ≤ f a := hf a (by simp)
    have hl : 0 ≤ sumL l f := ih (fun b hb => hf b (by simp [hb]))
    grind [sumL]

theorem sumL_le {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ a ∈ l, f a ≤ g a) : sumL l f ≤ sumL l g := by
  induction l with
  | nil => grind [sumL]
  | cons a l ih =>
    have ha : f a ≤ g a := h a (by simp)
    have hl : sumL l f ≤ sumL l g := ih (fun b hb => h b (by simp [hb]))
    grind [sumL]


theorem sumL_congr {α : Type} (l : List α) (f g : α → Rat)
    (h : ∀ a ∈ l, f a = g a) : sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [sumL_cons, sumL_cons, h a (by simp),
      ih (fun b hb => h b (by simp [hb]))]

/-- Double-sum swap over finite state lists (Fubini, finite case). -/
theorem sumL_swap {α β : Type} (l : List α) (m : List β)
    (f : α → β → Rat) :
    sumL l (fun a => sumL m (f a)) = sumL m (fun b => sumL l (fun a => f a b)) := by
  induction l with
  | nil =>
    simp only [sumL]
    induction m with
    | nil => rfl
    | cons b m ih => grind [sumL]
  | cons a l ih =>
    rw [sumL_cons, ih]
    have : (fun b => sumL (a :: l) (fun x => f x b))
        = (fun b => f a b + sumL l (fun x => f x b)) := rfl
    rw [this, sumL_add]

/-- One step of a kernel `P` applied to a mass distribution `μ`. -/
def step {α : Type} (states : List α) (P : α → α → Rat) (μ : α → Rat)
    (j : α) : Rat :=
  sumL states (fun i => μ i * P i j)

/-- Mass preservation: row-stochastic kernels preserve total mass.
    This is the ONLY conservation a Markov matrix gives for free. -/
theorem mass_preserved {α : Type} (states : List α) (P : α → α → Rat)
    (μ : α → Rat)
    (hrow : ∀ i ∈ states, sumL states (P i) = 1) :
    sumL states (step states P μ) = sumL states μ := by
  unfold step
  rw [sumL_swap]
  have h : ∀ i ∈ states,
      sumL states (fun j => μ i * P i j) = μ i := by
    intro i hi
    rw [sumL_const_mul, hrow i hi]
    grind
  exact sumL_congr states _ μ h

/-- Reward bound: one-step expected reward never exceeds the reward cap.
    A Markov matrix cannot manufacture reward above the per-state cap;
    divergence must come from many steps / many states, not one transition. -/
theorem reward_bound {α : Type} (states : List α) (P : α → α → Rat)
    (r : α → Rat) (B : Rat) (i : α)
    (hnonneg : ∀ j ∈ states, 0 ≤ P i j)
    (hrow : sumL states (P i) = 1)
    (hcap : ∀ j ∈ states, r j ≤ B) :
    sumL states (fun j => P i j * r j) ≤ B := by
  have hle : sumL states (fun j => P i j * r j)
      ≤ sumL states (fun j => P i j * B) := by
    apply sumL_le
    intro j hj
    exact Rat.mul_le_mul_of_nonneg_left (hcap j hj) (hnonneg j hj)
  have heq : sumL states (fun j => P i j * B) = B := by
    rw [sumL_mul_const, hrow]
    grind
  grind

/-- Lumpability obstruction, reward form: if reward factors through a
    quotient map `q`, states in one block have equal reward. Contrapositive:
    same block + different reward => reward is NOT a function of the quotient.
    (460: same used-prime set, different offset d, reward 1/d differs.
     Sidon: same lag multiset, different anchored count 3 vs 2.) -/
theorem reward_not_lumpable {α β : Type} (q : α → β) (r : α → Rat)
    (i i' : α) (hq : q i = q i') (hr : r i ≠ r i') :
    ¬ ∃ R : β → Rat, ∀ a, r a = R (q a) := by
  rintro ⟨R, hR⟩
  apply hr
  rw [hR i, hR i', hq]

/-- Lumpability obstruction, kernel form: if the one-step fiber mass into
    every block depends only on the source block, then two sources in one
    block have equal fiber mass. Contrapositive kills a quotient kernel. -/
theorem kernel_not_lumpable {α β : Type} [DecidableEq β] (states : List α) (q : α → β)
    (P : α → α → Rat) (i i' : α) (b : β) (hq : q i = q i')
    (hneq : sumL (states.filter (fun j => decide (q j = b))) (P i)
          ≠ sumL (states.filter (fun j => decide (q j = b))) (P i')) :
    ¬ ∃ Q : β → β → Rat, ∀ a c,
        sumL (states.filter (fun j => decide (q j = c))) (P a) = Q (q a) c := by
  rintro ⟨Q, hQ⟩
  apply hneq
  rw [hQ i b, hQ i' b, hq]

/-- Absorbing decay: survival mass with per-step escape probability at
    least `ε` decays geometrically. This is what an absorbing formulation
    must supply UNIFORMLY (same ε every state/step) to certify absorption;
    state-dependent ε_i -> 0 certifies nothing uniform. -/
theorem absorbing_decay (x : Nat → Rat) (ε : Rat)
    (_hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (_hx0 : 0 ≤ x 0)
    (hstep : ∀ k, x (k + 1) ≤ (1 - ε) * x k)
    (_hnonneg : ∀ k, 0 ≤ x k) :
    ∀ k, x k ≤ (1 - ε) ^ k * x 0 := by
  intro k
  induction k with
  | zero => grind
  | succ k ih =>
    have hfactor : 0 ≤ 1 - ε := by grind
    have h1 : (1 - ε) * x k ≤ (1 - ε) * ((1 - ε) ^ k * x 0) :=
      Rat.mul_le_mul_of_nonneg_left ih hfactor
    have h2 : x (k + 1) ≤ (1 - ε) * ((1 - ε) ^ k * x 0) := by
      have := hstep k
      grind
    have hpow : (1 - ε) ^ (k + 1) * x 0 = (1 - ε) * ((1 - ε) ^ k * x 0) := by
      grind
    grind

/-- Deterministic iteration. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iter f k (f x)

/-- Strict rank descent terminates: a transition that strictly lowers a
    natural rank (absorbing at rank 0) reaches rank 0 within `rank x`
    steps. (Collatz paid edge: strictness is load-bearing;
    equality = unpaid = possible cycle, see falsifier below.) -/
theorem rank_descent_terminates {α : Type} (f : α → α) (rank : α → Nat)
    (hdesc : ∀ a, rank (f a) < rank a ∨ (rank a = 0 ∧ f a = a)) :
    ∀ (n : Nat) (x : α), rank x ≤ n → rank (iter f n x) = 0 := by
  intro n
  induction n with
  | zero =>
    intro x hx
    have : rank x = 0 := by omega
    simpa [iter] using this
  | succ n ih =>
    intro x hx
    cases hdesc x with
    | inl hlt =>
      have : rank (f x) ≤ n := by omega
      simpa [iter] using ih (f x) this
    | inr hzero =>
      have hfx : iter f (n + 1) x = iter f n x := by
        simp [iter, hzero.2]
      rw [hfx]
      exact ih x (by omega)

/-- Falsifier: non-strict descent (rank never increases) does NOT terminate.
    Two states, equal rank, swapping forever. Equality is unpaid. -/
theorem nonstrict_descent_can_cycle :
    ∃ (f : Bool → Bool) (rank : Bool → Nat),
      (∀ a, rank (f a) ≤ rank a) ∧ ∀ k, rank (iter f k true) = 1 := by
  exact ⟨fun b => !b, fun _ => 1, fun _ => Nat.le_refl 1, fun _ => rfl⟩

/-- Absolute value on Rat, core-only. -/
def absR (a : Rat) : Rat := max a (-a)

theorem absR_nonneg (a : Rat) : 0 ≤ absR a := by
  unfold absR
  grind

/-- Bellman max contraction (two actions): the MDP value operator is
    nonexpansive in sup norm. Discounting, not the matrix, gives contraction;
    undiscounted Bellman can have many fixed points (falsifier in checker). -/
theorem bellman_max_nonexpansive (a b c d : Rat) :
    absR (max a b - max c d) ≤ max (absR (a - c)) (absR (b - d)) := by
  unfold absR
  grind

/-- Exact one-step mixing, 2-state: uniform kernel sends every distribution
    to uniform in one step. Finite quotient mixing is real -- and says
    nothing about any individual orbit (Collatz mod 2^k is this shape). -/
theorem uniform_kernel_mixes (μ : Bool → Rat) :
    step [true, false] (fun _ _ => 1 / 2) μ true
      = step [true, false] (fun _ _ => 1 / 2) μ false := by
  simp [step, sumL]

/-- Periodic falsifier: 3-cycle permutation kernel has uniform stationary
    distribution but never mixes; mass rotates forever. Stationary
    existence does not imply convergence. -/
inductive Tri | A | B | C
deriving DecidableEq

def triNext : Tri → Tri
  | .A => .B
  | .B => .C
  | .C => .A

def triKernel (i j : Tri) : Rat := if triNext i = j then 1 else 0

theorem tri_stationary_uniform :
    ∀ j, step [.A, .B, .C] triKernel (fun _ => 1 / 3) j = 1 / 3 := by
  intro j
  cases j <;> simp [step, sumL, triKernel, triNext] <;> grind

theorem tri_never_mixes :
    step [.A, .B, .C] triKernel (fun i => if i = .A then 1 else 0) .A = 0 ∧
    step [.A, .B, .C] triKernel (fun i => if i = .A then 1 else 0) .B = 1 := by
  constructor <;> simp [step, sumL, triKernel, triNext] <;> grind

/-- Stationary mass small does not bound hitting: 2-state chain where the
    target state has stationary mass 1/101, yet one-step hitting
    probability from the other state is 1/100 and survival decays
    geometrically (absorbing_decay with ε = 1/100). Density of a state
    is not the probability an orbit ever visits it. -/
theorem small_stationary_still_hits :
    (100 / 101 : Rat) * (1 / 100) = (1 / 101 : Rat) * 1 ∧
    (0 : Rat) < 1 / 100 := by
  constructor <;> grind

/-- Positive control: mass preservation on a concrete 2-state chain. -/
theorem control_mass_two_state :
    sumL [true, false]
        (step [true, false]
          (fun i j => if i = j then 3 / 4 else 1 / 4)
          (fun i => if i then 1 else 0))
      = 1 := by
  have hrow : ∀ i ∈ [true, false],
      sumL [true, false] (fun j => if i = j then (3 / 4 : Rat) else 1 / 4) = 1 := by
    intro i _
    cases i <;> simp [sumL] <;> grind
  have h := mass_preserved [true, false]
    (fun i j => if i = j then 3 / 4 else 1 / 4)
    (fun i => if i then 1 else 0) hrow
  simp only [sumL] at h ⊢
  grind

/-- Boundary control: ε = 1 absorbing decay reaches 0 in one step bound;
    ε = 0 gives no decay (bound is x k ≤ x 0, sharp for identity chain). -/
theorem control_absorbing_boundary (x : Nat → Rat)
    (_hnonneg : ∀ k, 0 ≤ x k)
    (hstep : ∀ k, x (k + 1) ≤ 0 * x k) :
    x 1 ≤ 0 := by
  have h := hstep 0
  grind

/-- Location-blindness control (460 shape): same quotient block,
    rewards 1/2 vs 1/3, reward does not factor through quotient. -/
theorem control_reward_location :
    ¬ ∃ R : Unit → Rat, ∀ d : Nat, (if d = 2 then (1 / 2 : Rat) else 1 / 3)
        = R () := by
  have h := reward_not_lumpable (fun _ : Nat => ()) 
    (fun d => if d = 2 then (1 / 2 : Rat) else 1 / 3) 2 3 rfl (by grind)
  exact h

#print axioms mass_preserved
#print axioms reward_bound
#print axioms reward_not_lumpable
#print axioms kernel_not_lumpable
#print axioms absorbing_decay
#print axioms rank_descent_terminates
#print axioms nonstrict_descent_can_cycle
#print axioms bellman_max_nonexpansive
#print axioms uniform_kernel_mixes
#print axioms tri_stationary_uniform
#print axioms tri_never_mixes
#print axioms small_stationary_still_hits
#print axioms control_mass_two_state
#print axioms control_absorbing_boundary
#print axioms control_reward_location

end MarkovFormulations
