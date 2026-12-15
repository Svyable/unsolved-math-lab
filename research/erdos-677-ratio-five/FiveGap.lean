import FiveRay
import FiveHeight

namespace Seven.Gap
set_option maxHeartbeats 5000000

private theorem lower {r q p : Int} (hr : 0 ≤ r) (hq : r ≤ q) (hp : q ≤ p) :
    (p-q)*r^6 ≤ p^7-q^7 := by
  have h1 := Int.mul_le_mul_of_nonneg_left (monoPow hr hq 6) (by omega : 0 ≤ p-q)
  have h2 := Int.mul_le_mul_of_nonneg_left (monoPow (by omega : 0 ≤ q) hp 6)
    (by omega : 0 ≤ p)
  rw [Int.sub_mul p q (q^6), show q*q^6=q^7 by grind] at h1
  rw [show p*p^6=p^7 by grind] at h2
  omega

private theorem upper {s t u v : Int} (a : Point s t) (b : Point u v)
    (h : t*u ≤ s*v) : (s*v-t*u)*s ≤ 1100*u := by
  have hs : 0 < s := Int.lt_of_lt_of_le (by decide) a.large
  have hu : 0 < u := Int.lt_of_lt_of_le (by decide) b.large
  have hh := lower (Int.mul_nonneg (by omega : 0 ≤ s) (by omega : 0 ≤ u))
    (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt a.gt) (by omega : 0 ≤ u)) h
  have ha := (control a).2.2.2.2.2
  have hb := (control b).2.2.2.2.1
  unfold A at ha hb
  have i := Int.mul_le_mul_of_nonneg_right ha (Int.pow_nonneg (by omega : 0 ≤ u) : 0 ≤ u^7)
  have j := Int.mul_pos (Int.pow_pos hs : 0 < s^7) hb
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (Int.pow_pos hs : 0 < s^5)
    (Int.pow_pos hu : 0 < u^6))
  calc
    _ = (s*v-t*u)*(s*u)^6 := by grind
    _ ≤ (s*v)^7-(t*u)^7 := hh
    _ = (25*s^7-t^7)*u^7 - s^7*(25*u^7-v^7) := by grind
    _ ≤ 1100*s^5*u^7 := by omega
    _ = _ := by grind

theorem determinant {s t u v : Int} (a : Point s t) (b : Point u v) (hu : s < u) :
    Int.gcd s t * Int.gcd u v * s.natAbs ≤ 1100*u.natAbs := by
  have hs : 0 < s := Int.lt_of_lt_of_le (by decide) a.large
  have hd : ((Int.gcd s t * Int.gcd u v : Nat) : Int) ∣ s*v-t*u := by
    rw [Int.natCast_mul]
    exact Int.dvd_sub (Int.mul_dvd_mul (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _))
      (Int.mul_dvd_mul (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _))
  have ne := ray a b hu
  have hbound : ((Int.gcd s t * Int.gcd u v : Nat) : Int)*s ≤ 1100*u := by
    by_cases h : t*u ≤ s*v
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right
        (Int.le_of_dvd (by omega) hd) (by omega)) (upper a b h)
    · have h' : v*s ≤ u*t := by rw [Int.mul_comm v, Int.mul_comm u]; omega
      have e : u*t-v*s = -(s*v-t*u) := by grind
      have hl := Int.le_of_dvd (by omega : 0 < u*t-v*s)
        (show ((Int.gcd s t * Int.gcd u v : Nat) : Int) ∣ u*t-v*s by
          rw [e]; exact Int.dvd_neg.mpr hd)
      have hj := upper b a h'
      have h1 := Int.mul_le_mul_of_nonneg_right hl (by omega : 0 ≤ s)
      have h2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hu) (by omega : 0 ≤ u*t-v*s)
      omega
  have eqs := Int.natAbs_of_nonneg (by omega : 0 ≤ s)
  have equ := Int.natAbs_of_nonneg (by omega : 0 ≤ u)
  apply Int.ofNat_le.mp
  rw [Int.natCast_mul, eqs, Int.natCast_mul 1100, equ]
  exact hbound

def X (n : Nat) : Int := (n : Int) + 4

private theorem toF (n : Nat) : (P n 7 : Int) = F (X n) := by
  simp only [P, Int.natCast_mul, Int.natCast_add, Int.natCast_zero, Int.natCast_one]
  unfold F X
  grind

private theorem residue (n : Nat) :
    0 < D (n%60) 7 ∧ D (n%60) 7 % 25 ≠ 0 ∧
      (D (n%60) 7 % 5 = 0 ↔ X n % 5 = 2 ∨ X n % 5 = 3) := by
  have ht : ∀ i : Fin 60, 0 < D i.val 7 ∧ D i.val 7 % 25 ≠ 0 ∧
      (D i.val 7 % 5 = 0 ↔ X i.val % 5 = 2 ∨ X i.val % 5 = 3) := by decide
  have h := ht ⟨n%60, by omega⟩
  change 0 < D (n%60) 7 ∧ D (n%60) 7 % 25 ≠ 0 ∧
      (D (n%60) 7 % 5 = 0 ↔ X (n%60) % 5 = 2 ∨ X (n%60) % 5 = 3) at h
  rwa [show X (n%60)%5=X n%5 by unfold X; omega] at h

/-- Actual disjoint length-seven collision with product ratio five. -/
structure Five (n m : Nat) : Prop where
  disjoint : n+7 ≤ m
  collision : M m 7 = M n 7
  ratio : D (m%60) 7 = 5*D (n%60) 7

def common (n m : Nat) := Int.gcd (Z (X n)) (Z (X m))

theorem extract {n m : Nat} (c : Five n m) :
    Point (Z (X n)) (Z (X m)) ∧ n+4 ≤ 10^22 * common n m ^ 6 := by
  have h := (exact_equation n m).mp c.collision
  rw [c.ratio, ← Nat.mul_assoc, Nat.mul_comm (P n 7) 5] at h
  have hn := residue n
  have hm := residue m
  have hp := Nat.eq_of_mul_eq_mul_right hn.1 h
  have hf : F (X m) = 5 * F (X n) := by
    rw [← toF, ← toF, hp, Int.natCast_mul]; rfl
  have hx : 4 ≤ X n := by unfold X; omega
  have hy : X n + 7 ≤ X m := by have := c.disjoint; unfold X; omega
  have hr := c.ratio
  obtain ⟨a, hxy⟩ := shape hx hy hf
  have ht := height hx (by omega : 0 < X m) hxy (by omega) (by omega) hf
  refine ⟨a, ?_⟩
  unfold common
  exact Nat.le_trans (by unfold X; omega : n+4 ≤ (X n).natAbs) ht

#print axioms determinant
#print axioms extract
end Seven.Gap
