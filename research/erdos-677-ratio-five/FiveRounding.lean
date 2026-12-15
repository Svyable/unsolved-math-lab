import FiveShape

namespace Seven.Gap
set_option maxHeartbeats 6000000

/-- The square correction gives a strictly one-sided error, small enough
to recover the common factor by a single square-root rounding. -/
theorem bracket {s t : Int} (h : Point s t) :
    25*s^7 < (t+1)^7 ∧ 42*A s t 5 < A s t 7 ∧
    s*(A s t 7-42*A s t 5) < 2*A s t 7 := by
  have hs := h.large
  have ht := h.gt
  have hp : 0 ≤ s := by omega
  have hn : 0 ≤ t := by omega
  have h2 := step hp hs 2
  have h3 := step hp hs 3
  have h4 := step hp hs 4
  have h5 := step hp hs 5
  have h6 := step hp hs 6
  simp only [Nat.reduceAdd] at h2 h3 h4 h5 h6
  have h0 : 0 < s^2 := Int.pow_pos (by omega)
  have c := (control h).2.2.2.2
  unfold A at c
  have near : 3*s ≤ 2*t := by
    apply Classical.byContradiction
    intro he
    have hl := monoPow (by omega : 0 ≤ 2*t) (by omega : 2*t ≤ 3*s) 7
    rw [Int.mul_pow, Int.mul_pow] at hl
    omega
  have far : 5*t ≤ 8*s := by
    apply Classical.byContradiction
    intro he
    have hl := monoPow (by omega : 0 ≤ 8*s) (by omega : 8*s ≤ 5*t) 7
    rw [Int.mul_pow, Int.mul_pow] at hl
    omega
  have e := relation h
  have l6 := monoPow (by omega : 0 ≤ 3*s) near 6
  have u5 := monoPow (by omega : 0 ≤ 5*t) far 5
  have u4 := monoPow (by omega : 0 ≤ 5*t) far 4
  rw [Int.mul_pow, Int.mul_pow] at l6 u5 u4
  have n2 := Int.pow_nonneg (m:=2) hn
  have n3 := Int.pow_nonneg (m:=3) hn
  have n4 := Int.pow_nonneg (m:=4) hn
  have bump := Int.mul_le_mul_of_nonneg_left (monoPow hn (by omega : t ≤ t+1) 6)
    (by omega : 0 ≤ t+1)
  rw [Int.add_mul, Int.one_mul, show t*t^6=t^7 by grind,
    show (t+1)*(t+1)^6=(t+1)^7 by grind] at bump
  have d : A s t 7-42*A s t 5 ≤ 1100*s^4 := by
    have hA := (control h).2.1
    have hB := (control h).2.2.1
    have hC : A s t 4 ≤ 25*s^4 := by unfold A; omega
    omega
  have k := Int.mul_le_mul_of_nonneg_left d hp
  rw [Int.mul_left_comm s 1100, show s*s^4=s^5 by grind] at k
  unfold A at e k ⊢
  omega

private theorem scaleA (g q p : Int) (i : Nat) :
    A (g*q) (g*p) i = g^i * A q p i := by
  unfold A
  rw [Int.mul_pow, Int.mul_pow]
  grind

theorem round {g q p : Int} (hg : 0 < g) (h : Point (g*q) (g*p)) :
    p^7 < 25*q^7 ∧ 25*q^7 < (p+1)^7 ∧
    (g-1)^2 * A q p 7 < 42*A q p 5 ∧ 42*A q p 5 < g^2*A q p 7 := by
  have hs := h.large
  have ht := h.gt
  have hn := h.close
  have d1 : g ∣ g*p-g*q := Int.dvd_sub (Int.dvd_mul_right ..) (Int.dvd_mul_right ..)
  have d2 : g ∣ g*q+g*q-g*p :=
    Int.dvd_sub (Int.dvd_add (Int.dvd_mul_right ..) (Int.dvd_mul_right ..)) (Int.dvd_mul_right ..)
  have hd1 := Int.le_of_dvd (by omega) d1
  have hd2 := Int.le_of_dvd (by omega) d2
  have d : g+g ≤ g*q := by omega
  obtain ⟨hu,hl,hr⟩ := bracket h
  have hpos := (control h).2.2.2.2.1
  have hstep := Int.mul_le_mul_of_nonneg_right d
    (by omega : 0 ≤ A (g*q) (g*p) 7-42*A (g*q) (g*p) 5)
  rw [Int.add_mul] at hstep
  have hh : g*(A (g*q) (g*p) 7-42*A (g*q) (g*p) 5) < A (g*q) (g*p) 7 := by omega
  have hg5 : 0 < g^5 := Int.pow_pos hg
  have hg7 : 0 < g^7 := Int.pow_pos hg
  have he : (g-1)^2 * A (g*q) (g*p) 7 < g^2 * (42*A (g*q) (g*p) 5) := by
    have he1 : (g-1)*A (g*q) (g*p) 7 < g*(42*A (g*q) (g*p) 5) := by
      rw [Int.mul_sub] at hh
      rw [Int.sub_mul, Int.one_mul]
      omega
    have he2 := Int.mul_lt_mul_of_pos_left he1 hg
    have hgc := Int.mul_nonneg (by omega : 0 ≤ g-1) (Int.le_of_lt hpos)
    rw [show (g-1)^2 = g*(g-1)-(g-1) by grind, Int.sub_mul, Int.mul_assoc,
      show g^2=g*g by grind, Int.mul_assoc]
    omega
  rw [scaleA,scaleA] at he hl
  rw [scaleA] at hpos
  have hu' := Int.lt_of_lt_of_le hu (monoPow (by omega : 0 ≤ g*p+1)
    (by rw [Int.mul_add, Int.mul_one]; omega : g*p+1 ≤ g*(p+1)) 7)
  rw [Int.mul_pow, Int.mul_pow, Int.mul_left_comm 25] at hu'
  have hc : 0 < A q p 7 := by
    apply Classical.byContradiction
    intro he'
    have := Int.mul_le_mul_of_nonneg_left (by omega : A q p 7 ≤ 0) (Int.le_of_lt hg7)
    rw [Int.mul_zero] at this
    omega
  refine ⟨by unfold A at hc; omega, Int.lt_of_mul_lt_mul_left hu' (Int.le_of_lt hg7), ?_, ?_⟩
  · apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hg7)
    rw [Int.mul_left_comm ((g-1)^2), Int.mul_left_comm 42, ← Int.mul_assoc (g^2),
        show g^2*g^5=g^7 by grind] at he
    exact he
  · apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt hg5)
    rw [Int.mul_left_comm 42, show g^7=g^5*g^2 by grind, Int.mul_assoc] at hl
    exact hl

#print axioms bracket
#print axioms round
end Seven.Gap
