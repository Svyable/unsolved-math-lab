import Init
import Lean.Elab.Tactic.Omega

/-! Exact finite arithmetic for the left- versus right-endpoint
normalizations of sums of squared gaps. -/
namespace Erdos489.GapEndpoint

abbrev Edge := Nat × Nat

def gapCost (p : Edge) := (p.2-p.1)^2

def left (x : Nat) (es : List Edge) :=
  (es.map fun p => if p.1 < x then gapCost p else 0).sum

def right (x : Nat) (es : List Edge) :=
  (es.map fun p => if p.2 ≤ x then gapCost p else 0).sum

def crossing (x : Nat) (es : List Edge) :=
  (es.map fun p => if p.1 < x ∧ x < p.2 then gapCost p else 0).sum

theorem left_eq_right_add_crossing (x : Nat) (es : List Edge)
    (h : ∀ p ∈ es, p.1 < p.2) :
    left x es = right x es + crossing x es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ht := ih (fun p hp => h p (List.mem_cons_of_mem e hp))
    have he := h e (by simp)
    by_cases hl : e.1 < x <;> by_cases hr : e.2 ≤ x <;>
      simp [left,right,crossing,hl,hr,show x < e.2 ↔ ¬ e.2 ≤ x by omega] at ht ⊢ <;> omega

/-- Ordered, disjoint gap interiors cannot contain the same cutoff. -/
theorem crossing_unique (x : Nat) (es : List Edge)
    (hs : es.Pairwise (fun a b => a.2 ≤ b.1)) :
    ∀ a ∈ es, ∀ b ∈ es, a.1 < x → x < a.2 → b.1 < x → x < b.2 → a=b := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have hs := List.pairwise_cons.mp hs
    intro a ha b hb hal har hbl hbr
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · rfl
    · have h := hs.1 b hb
      omega
    · have h := hs.1 a ha
      omega
    · exact ih hs.2 a ha b hb hal har hbl hbr

/-- Scaled arithmetic. Q is a common denominator, C/Q the reference
slope and E/Q its error. The crossing cost comes from a jump in two
cumulative endpoint values that are within their linear envelopes. -/
theorem endpoint_jump_budget (a x b Q C E : Nat)
    (ha : a ≤ x) (hb : x ≤ b)
    (h : Q*(b-a)^2 ≤ C*(b-a) + E*(a+b)) :
    Q*Q*(b-a)^2 ≤ (2*(C+E))^2 + 4*Q*E*x := by
  let g := b-a
  let A := C+E
  change Q*g^2 ≤ C*g + E*(a+b) at h
  change Q*Q*g^2 ≤ (2*A)^2 + 4*Q*E*x
  have hab : a+b ≤ 2*x+g := by dsimp [g]; omega
  have hmul : E*(a+b) ≤ 2*E*x + E*g := by
    calc E*(a+b) ≤ E*(2*x+g) := Nat.mul_le_mul_left E hab
      _ = 2*E*x+E*g := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm E 2]
  have hs : Q*g*g ≤ A*g + 2*E*x := by
    rw [Nat.pow_succ, Nat.pow_one, ← Nat.mul_assoc] at h
    dsimp [A]
    rw [Nat.add_mul]
    omega
  have hEq : Q*Q*g^2 = Q*(Q*g*g) := by
    rw [Nat.pow_succ, Nat.pow_one]
    ac_rfl
  rw [hEq]
  by_cases hbig : 2*A ≤ Q*g
  · have hx := Nat.mul_le_mul_right g hbig
    rw [Nat.mul_assoc] at hx
    have h2 : Q*g*g ≤ 4*E*x := by
      rw [show 4*E*x = 2*(2*E*x) by
        change (2*2)*E*x = 2*(2*E*x)
        ac_rfl]
      omega
    have h3 := Nat.mul_le_mul_left Q h2
    have hform : Q*(4*E*x)=4*Q*E*x := by ac_rfl
    rw [hform] at h3
    omega
  · have hsmall : Q*g ≤ 2*A := by omega
    have hm := Nat.mul_le_mul hsmall hsmall
    have hl : Q*(Q*g*g) = (Q*g)*(Q*g) := by ac_rfl
    rw [hl,Nat.pow_succ,Nat.pow_one]
    omega

/-- Correct both endpoint choices on a strict interior cutoff of a
specified consecutive edge. This combines the jump and crossing,
rather than assuming an unproved bound for the terminal gap. -/
theorem split_endpoint_telescope (L R : List Edge) (a x b : Nat)
    (ha : a < x) (hb : x < b)
    (hL : ∀ p ∈ L, p.1 < p.2 ∧ p.2 ≤ a)
    (hR : ∀ p ∈ R, b ≤ p.1 ∧ p.1 < p.2) :
    let all := L ++ (a,b) :: R
    left x all = right x all + (b-a)^2 ∧
      right b all = right a all + (b-a)^2 ∧
      left b all = left a all + (b-a)^2 := by
  have old (t : Nat) (ht : a ≤ t) :
      left t L = (L.map gapCost).sum ∧ right t L = (L.map gapCost).sum := by
    induction L with
    | nil => exact ⟨rfl,rfl⟩
    | cons p ps ih =>
      have hp := hL p (by simp)
      obtain ⟨hl,hr⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem p hq))
      simp [left,right, show p.1 < t by omega, show p.2 ≤ t by omega,
        show (ps.map (fun p => if p.1 < t then gapCost p else 0)).sum = _ from hl,
        show (ps.map (fun p => if p.2 ≤ t then gapCost p else 0)).sum = _ from hr]
  have new (t : Nat) (ht : t ≤ b) : left t R = 0 ∧ right t R = 0 := by
    induction R with
    | nil => exact ⟨rfl,rfl⟩
    | cons p ps ih =>
      have hp := hR p (by simp)
      obtain ⟨hl,hr⟩ := ih (fun q hq => hR q (List.mem_cons_of_mem p hq))
      simp [left,right, show ¬ p.1 < t by omega, show ¬ p.2 ≤ t by omega,
        show (ps.map (fun p => if p.1 < t then gapCost p else 0)).sum = 0 from hl,
        show (ps.map (fun p => if p.2 ≤ t then gapCost p else 0)).sum = 0 from hr]
  have hl (t : Nat) : left t (L ++ (a,b)::R) =
      left t L + ((if a<t then (b-a)^2 else 0) + left t R) := by
    simp [left, gapCost, List.map_append, List.sum_append]
  have hr (t : Nat) : right t (L ++ (a,b)::R) =
      right t L + ((if b≤t then (b-a)^2 else 0) + right t R) := by
    simp [right, gapCost, List.map_append, List.sum_append]
  dsimp only
  rw [hl,hr,hr,hr,hl,hl]
  simp [(old x (by omega)).1,(old x (by omega)).2,(old a (by omega)).1,
    (old a (by omega)).2,(old b (by omega)).1,(old b (by omega)).2,
    (new a (by omega)).1,(new a (by omega)).2,(new b (by omega)).1,
    (new b (by omega)).2,(new x (by omega)).1,(new x (by omega)).2,
    ha, show ¬ b ≤ x by omega, show ¬ b ≤ a by omega, show a<b by omega]

end Erdos489.GapEndpoint

#print axioms Erdos489.GapEndpoint.left_eq_right_add_crossing
#print axioms Erdos489.GapEndpoint.crossing_unique
#print axioms Erdos489.GapEndpoint.endpoint_jump_budget

#print axioms Erdos489.GapEndpoint.split_endpoint_telescope
