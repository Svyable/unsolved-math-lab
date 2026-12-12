import Init
namespace Seven
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

def M (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => Nat.lcm (M n k) (n+k+1)

def P (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => P n k * (n+k+1)

def D (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => D n k * Nat.gcd (M 0 k) (n+k+1)

theorem universal (n k t : Nat) : M n k ∣ t ↔
    ∀ i : Nat, 1 ≤ i → i ≤ k → n+i ∣ t := by
  induction k with
  | zero => simp [M]; intro i hi he; omega
  | succ k ih =>
    rw [M, Nat.lcm_dvd_iff, ih]
    constructor
    · rintro ⟨h,hk⟩ i hi hle
      by_cases he : i=k+1
      · rw [he,← Nat.add_assoc]; exact hk
      · exact h i hi (by omega)
    · intro h
      exact ⟨fun i hi hle => h i hi (by omega), by
        rw [Nat.add_assoc]; exact h _ (by omega) (by omega)⟩

private theorem posM (n k : Nat) : 0 < M n k := by
  induction k with
  | zero => simp [M]
  | succ k ih => exact Nat.lcm_pos ih (by omega)

private theorem posD (n k : Nat) : 0 < D n k := by
  induction k with
  | zero => simp [D]
  | succ k ih => exact Nat.mul_pos ih (Nat.gcd_pos_of_pos_right _ (by omega))

private theorem gcd_test (n k z t : Nat)
    (hc : ∀ i : Nat, 1 ≤ i → i ≤ k → Nat.gcd (n+i) z ∣ t) :
    Nat.gcd (M n k) z ∣ t := by
  let g := Nat.gcd (M n k) z
  obtain ⟨b,hb⟩ := Nat.gcd_dvd_left (M n k) z
  change M n k = g*b at hb
  have hpos : 0 < b := by
    have h := posM n k
    by_cases e : b=0
    · rw [e,Nat.mul_zero] at hb; omega
    · omega
  apply Nat.dvd_of_mul_dvd_mul_right hpos
  change g*b ∣ t*b
  rw [← hb]
  apply (universal _ _ _).mpr
  intro i h1 h2
  have hdiv := (universal n k (M n k)).mp (Nat.dvd_refl _) i h1 h2
  rw [hb] at hdiv
  have hmul := Nat.dvd_gcd (Nat.dvd_mul_right (n+i) b) hdiv
  rw [Nat.gcd_mul_right] at hmul
  have hgz : Nat.gcd (n+i) g ∣ Nat.gcd (n+i) z :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  exact Nat.dvd_trans hmul (Nat.mul_dvd_mul_right (Nat.dvd_trans hgz (hc i h1 h2)) b)

private theorem reflect (n k i : Nat) (hi : 1 ≤ i) (hik : i ≤ k) :
    Nat.gcd (n+i) (n+k+1) = Nat.gcd (0+(k+1-i)) (n+k+1) := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · rw [show 0+(k+1-i) = n+k+1-(n+i) by omega]
      exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    · exact Nat.gcd_dvd_right _ _
  · apply Nat.dvd_gcd
    · rw [show n+i = n+k+1-(0+(k+1-i)) by omega]
      exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    · exact Nat.gcd_dvd_right _ _

theorem carry (n k : Nat) :
    Nat.gcd (M n k) (n+k+1) = Nat.gcd (M 0 k) (n+k+1) := by
  apply Nat.dvd_antisymm
  · apply gcd_test
    intro i h1 h2
    rw [reflect n k i h1 h2]
    exact Nat.gcd_dvd_gcd_of_dvd_left _
      ((universal 0 k _).mp (Nat.dvd_refl _) _ (by omega) (by omega))
  · apply gcd_test
    intro i h1 h2
    have he := reflect n k (k+1-i) (by omega) (by omega)
    rw [show k+1-(k+1-i) = i by omega] at he
    rw [← he]
    exact Nat.gcd_dvd_gcd_of_dvd_left _
      ((universal n k _).mp (Nat.dvd_refl _) _ (by omega) (by omega))

theorem correction (n k : Nat) : P n k = D n k * M n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [P, D, M, ← carry, Nat.mul_assoc, Nat.gcd_mul_lcm, ih, Nat.mul_assoc]

theorem period (n k T : Nat) (ht : ∀ j, j < k → M 0 j ∣ T) : D (n+T) k = D n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [D,D,ih (fun j hj => ht j (by omega))]
    obtain ⟨v,hv⟩ := ht k (by omega)
    rw [show n+T+k+1=n+k+1+v*M 0 k by rw [Nat.mul_comm v,← hv]; omega,
      Nat.gcd_add_mul_right_right]

theorem mod60 (n : Nat) : D n 7 = D (n%60) 7 := by
  have ht : ∀ j, j < 7 → M 0 j ∣ 60*(n/60) := by
    intro j hj
    refine Nat.dvd_trans ?_ (Nat.dvd_mul_right 60 (n/60))
    have hj' : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases hj' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have h := period (n%60) 7 _ ht
  rw [Nat.mod_add_div] at h
  exact h

theorem exact_equation (n m : Nat) :
    M m 7 = M n 7 ↔ P m 7 * D (n%60) 7 = P n 7 * D (m%60) 7 := by
  rw [← mod60,← mod60, correction, correction]
  rw [show D m 7 * M m 7 * D n 7 = D n 7 * D m 7 * M m 7 by ac_rfl,
      show D n 7 * M n 7 * D m 7 = D n 7 * D m 7 * M n 7 by ac_rfl]
  exact ⟨congrArg _,Nat.mul_left_cancel (Nat.mul_pos (posD n 7) (posD m 7))⟩

private theorem growth (n m k : Nat) (h : n<m) : P n (k+1) < P m (k+1) := by
  induction k with
  | zero => simp [P,h]
  | succ k ih =>
    change P n (k+1) * (n+(k+1)+1) < P m (k+1) * (m+(k+1)+1)
    exact Nat.mul_lt_mul_of_lt_of_lt ih (by omega)

theorem rising (n m : Nat) (hn : n+7 ≤ m) (h : M m 7 = M n 7) :
    D (n%60) 7 < D (m%60) 7 := by
  rw [← mod60, ← mod60]
  have hg : P n 7 < P m 7 := growth n m 6 (by omega)
  rw [correction,correction,h] at hg
  exact Nat.lt_of_mul_lt_mul_right hg

theorem residue_table : ∀ i : Fin 60, 12 ∣ D i.val 7 ∧ D i.val 7 ∣ 720 := by decide

theorem minimum_period (T : Nat) (h : ∀ n, D (n+T) 7 = D n 7) : 60 ∣ T := by
  have test : ∀ i : Fin 60, D i.val 7 = 12 → D (1+i.val) 7 = 48 →
      D (2+i.val) 7 = 72 → D (3+i.val) 7 = 240 → i.val = 0 := by decide
  have aux (j : Nat) : D (j+T%60) 7 = D j 7 := by
    rw [← h j, mod60 (j+T%60),mod60 (j+T),Nat.add_mod_mod]
  have hh := test ⟨T%60, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  exact hh (by simpa using (aux 0).trans (show D 0 7 = 12 by decide))
    (by exact (aux 1).trans (by decide))
    (by exact (aux 2).trans (by decide)) (by exact (aux 3).trans (by decide))

theorem controls :
    M 4 3 = 210 ∧ M 13 2 = 210 ∧ M 3 4 = 420 ∧ M 19 2 = 420 ∧
    M 2 3 = M 3 3 ∧ M 0 7 ≠ M 7 7 ∧ M 0 1 = 1 := by decide

theorem five {n m : Nat} (hn : n%60=0) (hm : m%60=4) :
    M m 7 = M n 7 ↔ P m 7 = 5 * P n 7 := by
  rw [exact_equation, hn, hm, show D 0 7 = 12 by decide, show D 4 7 = 60 by decide]
  omega

#print axioms five
#print axioms universal
#print axioms carry
#print axioms correction
#print axioms period
#print axioms mod60
#print axioms exact_equation
#print axioms rising
#print axioms residue_table
#print axioms minimum_period
#print axioms controls
end Seven
