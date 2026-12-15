import FiveAux
namespace Seven.Gap
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def weight : List (Int × Nat × Nat) → Nat
  | [] => 0
  | (c,_,j)::r => c.natAbs * 2^j + weight r

def small (r : List (Int × Nat × Nat)) : Bool :=
  r.all fun (_,i,j) => decide (i+j ≤ 11)

private theorem estimate (r : List (Int × Nat × Nat)) (x y : Int)
    (hr : small r = true) (hx : 0 < x.natAbs) (hy : y.natAbs ≤ 2*x.natAbs) :
    (eval r x y).natAbs ≤ weight r * x.natAbs^11 := by
  induction r with
  | nil => simp [weight, eval]
  | cons a r ih =>
    obtain ⟨c,i,j⟩ := a
    simp only [small, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hr
    rw [eval, weight, Nat.add_mul]
    refine Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add ?_ (ih hr.2))
    simp only [Int.natAbs_mul, Int.natAbs_pow]
    calc
      _ ≤ c.natAbs * x.natAbs ^ i * (2*x.natAbs)^j :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy _)
      _ = c.natAbs * 2^j * x.natAbs^(i+j) := by rw [Nat.mul_pow, Nat.pow_add]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx hr.1)

private theorem modmul {a b c d : Int} (h : a%5=c%5) (k : b%5=d%5) :
    a*b%5=c*d%5 := by rw [Int.mul_emod, h, k, ← Int.mul_emod]

private theorem modpow {a c : Int} (h : a%5=c%5) (k : Nat) :
    a^k%5=c^k%5 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Int.pow_succ, Int.pow_succ]; exact modmul ih h

private theorem modeval (r : List (Int × Nat × Nat)) {x y u v : Int}
    (hx : x%5=u%5) (hy : y%5=v%5) :
    eval r x y%5 = eval r u v%5 := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨c,i,j⟩ := a
    have h := modmul (modmul (show c%5=c%5 from rfl) (modpow hx i)) (modpow hy j)
    rw [eval, eval, Int.add_emod, ih, h, ← Int.add_emod]

theorem nonvanishing {x y : Int} (hx : x%5≠2 ∧ x%5≠3) (hy : y%5=2 ∨ y%5=3) :
    eval terms x y ≠ 0 := by
  intro h
  have hh := modeval terms (x := x) (y := y) (u := x%5) (v := y%5)
    (by omega) (by omega)
  rw [h] at hh
  have hc : x%5=0 ∨ x%5=1 ∨ x%5=4 := by omega
  rcases hc with hc|hc|hc <;> rcases hy with hy|hy <;> rw [hc,hy] at hh <;>
    exact (by decide : ¬ _) hh

theorem pole {x y : Int} (hf : F y = 5 * F x) :
    (Z x).natAbs ^ 6 ∣ (Int.gcd (Z x) (Z y)) ^ 6 * (eval terms x y).natAbs := by
  have h := identity x y
  rw [hf, Int.sub_self, Int.mul_zero, Int.zero_add] at h
  have hd : Z x ^ 6 ∣ Z y ^ 6 * eval terms x y := ⟨_, h⟩
  have he := Int.dvd_gcd_mul_iff_dvd_mul.mpr hd
  rw [Int.pow_gcd_pow] at he
  have hh := Int.natAbs_dvd_natAbs.mpr he
  simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] using hh

theorem height {x y : Int} (hx : 4 ≤ x) (hy : 0 < y) (hxy : y ≤ 2*x)
    (rx : x%5≠2 ∧ x%5≠3) (ry : y%5=2 ∨ y%5=3) (hf : F y = 5 * F x) :
    x.natAbs ≤ 10^22 * (Int.gcd (Z x) (Z y))^6 := by
  have hx' : 0 < x.natAbs := by omega
  have he := estimate terms x y (by decide) hx' (by omega)
  have hn := Nat.le_of_dvd (Nat.mul_pos
    (Nat.pow_pos (Int.gcd_pos_of_ne_zero_left (Z y) (show Z x ≠ 0 by
      unfold Z; have := Int.mul_le_mul_of_nonneg_left hx (by omega : 0 ≤ x)
      rw [Int.pow_succ, Int.pow_one]; omega)))
    (Int.natAbs_pos.mpr (nonvanishing rx ry))) (pole hf)
  have hs : x.natAbs^2 ≤ 2*(Z x).natAbs := by
    have heq : (x.natAbs : Int)^2 = x^2 := Int.natAbs_pow_two x
    have ht : x^2 ≥ 4*x := by
      rw [Int.pow_succ, Int.pow_one]
      exact Int.mul_le_mul_of_nonneg_right hx (by omega)
    unfold Z
    rw [← Int.natCast_pow] at heq
    omega
  have hw : 2^6 * weight terms ≤ 10^22 := by decide
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hx' : 0 < x.natAbs^11)
  calc
    _ = (x.natAbs^2)^6 := by rw [← Nat.pow_mul]; exact Nat.pow_succ'.symm
    _ ≤ (2*(Z x).natAbs)^6 := Nat.pow_le_pow_left hs _
    _ = 2^6 * (Z x).natAbs^6 := Nat.mul_pow ..
    _ ≤ 2^6 * ((Int.gcd (Z x) (Z y))^6 * (weight terms * x.natAbs^11)) :=
      Nat.mul_le_mul_left _ (Nat.le_trans hn (Nat.mul_le_mul_left _ he))
    _ = (2^6 * weight terms) * (Int.gcd (Z x) (Z y))^6 * x.natAbs^11 := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hw)

#print axioms nonvanishing
#print axioms pole
#print axioms height
end Seven.Gap
