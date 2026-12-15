import FiveAux
namespace Seven.Gap
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

theorem monoPow {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) (k : Nat) : a^k ≤ b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih ha)
      (Int.mul_le_mul_of_nonneg_left hab (Int.pow_nonneg (by omega)))

theorem step {s c : Int} (hp : 0 ≤ s) (h : c ≤ s) (k : Nat) : c*s^k ≤ s^(k+1) := by
  rw [Int.pow_succ']
  exact Int.mul_le_mul_of_nonneg_right h (Int.pow_nonneg hp)

def W (s : Int) := s^7 - 42*s^5 - 44*s^4 + 465*s^3 + 900*s^2

theorem centered (x : Int) : W (Z x) = F x ^ 2 := by
  unfold W Z F
  grind

private theorem rangeW {s : Int} (h : 12 ≤ s) : 2*s^7 ≤ 3*W s ∧ W s ≤ s^7 := by
  have hp : 0 ≤ s := by omega
  have h2 := step hp h 2
  have h3 := step hp h 3
  have h4 := step hp h 4
  have h5 := step hp h 5
  have h6 := step hp h 6
  simp only [Nat.reduceAdd] at h2 h3 h4 h5 h6
  have h0 : 0 ≤ s^2 := Int.pow_nonneg hp
  unfold W
  omega

structure Point (s t : Int) : Prop where
  large : 100 ≤ s
  gt : s < t
  close : 5*t ≤ 9*s
  eq : W t = 25 * W s

theorem shape {x y : Int} (hx : 4 ≤ x) (hy : x+7 ≤ y)
    (hf : F y = 5*F x) : Point (Z x) (Z y) ∧ y ≤ 2*x := by
  have he : W (Z y) = 25 * W (Z x) := by
    rw [centered, centered, hf, Int.mul_pow]
    rfl
  have hx2 := monoPow (by decide : (0:Int) ≤ 4) hx 2
  have hy2 := monoPow (by omega : 0 ≤ x+7) hy 2
  rw [show (x+7)^2 = x^2+14*x+49 by grind] at hy2
  have hs : 12 ≤ Z x := by unfold Z; omega
  have ht : Z x < Z y := by unfold Z; omega
  have hl := (rangeW hs).2
  have hu := (rangeW (s:=Z y) (by omega)).1
  have hrat : 5*Z y ≤ 9*Z x := by
    apply Classical.byContradiction; intro h
    have hp : 0 < Z x ^ 7 := Int.pow_pos (by omega)
    have h7 := monoPow (by omega : 0 ≤ 9*Z x) (by omega : 9*Z x ≤ 5*Z y) 7
    rw [Int.mul_pow, Int.mul_pow] at h7
    omega
  have h11 : 11 ≤ x := by
    apply Classical.byContradiction; intro h
    have hsq := Int.mul_le_mul_of_nonneg_right (by omega : x ≤ 10) (by omega : 0 ≤ x)
    rw [show x*x=x^2 by grind] at hsq
    unfold Z at hrat
    omega
  have hh := monoPow (by decide : (0:Int) ≤ 11) h11 2
  refine ⟨⟨by unfold Z; omega, ht, hrat, he⟩, ?_⟩
  apply Classical.byContradiction; intro h
  have hsq := monoPow (by omega : 0 ≤ 2*x) (by omega : 2*x ≤ y) 2
  rw [Int.mul_pow] at hsq
  unfold Z at hrat
  omega

def A (s t : Int) (i : Nat) := 25*s^i - t^i

theorem relation {s t : Int} (h : Point s t) :
    A s t 7 = 42*A s t 5 + 44*A s t 4 - 465*A s t 3 - 900*A s t 2 := by
  have he := h.eq
  unfold W at he
  unfold A
  omega

theorem control {s t : Int} (h : Point s t) :
    4*465*A s t 3 + 5*900*A s t 2 < 42*A s t 5 ∧
    0 ≤ A s t 2 ∧ 0 ≤ A s t 3 ∧ 0 ≤ A s t 4 ∧
    0 < A s t 7 ∧ A s t 7 ≤ 1100*s^5 := by
  have hs := h.large
  have hg := h.gt
  have hp : 0 ≤ s := by omega
  have h2 := step hp hs 2
  have h3 := step hp hs 3
  have h4 := step hp hs 4
  simp only [Nat.reduceAdd] at h2 h3 h4
  have h0 : 0 < s^2 := Int.pow_pos (by omega)
  have hq (k : Nat) := monoPow (by omega : 0 ≤ 5*t) h.close k
  have q2 := hq 2
  have q3 := hq 3
  have q4 := hq 4
  have q5 := hq 5
  rw [Int.mul_pow, Int.mul_pow] at q2 q3 q4 q5
  have e := relation h
  have n2 : 0 ≤ t^2 := Int.pow_nonneg (by omega)
  have n3 : 0 ≤ t^3 := Int.pow_nonneg (by omega)
  have n4 : 0 ≤ t^4 := Int.pow_nonneg (by omega)
  have n5 : 0 ≤ t^5 := Int.pow_nonneg (by omega)
  unfold A at e ⊢
  omega

#print axioms shape
#print axioms control
end Seven.Gap
