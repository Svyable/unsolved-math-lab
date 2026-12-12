import FiveGap

namespace Seven.Gap
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 512

private theorem zFacts (n : Nat) :
    (Z (X n)).natAbs + 4 = (n+4)^2 := by
  have he : Z (X n) = ((n+4 : Nat) : Int)^2 - 4 := by
    unfold Z X
    rw [Int.natCast_add]
    rfl
  rw [he, ← Int.natCast_pow]
  have h := Nat.pow_le_pow_left (by omega : 4 ≤ n+4) 2
  omega

private theorem grow {n k : Nat} (h : n < k) : Z (X n) < Z (X k) := by
  have hp := Nat.pow_lt_pow_left (by omega : n+4 < k+4) (by decide : 2 ≠ 0)
  have eq (z : Nat) : Z (X z) = (((z+4)^2 : Nat) : Int)-4 := by
    unfold Z X
    rw [Int.natCast_pow, Int.natCast_add]
    rfl
  rw [eq, eq]
  omega

private theorem combine {x y g h : Nat} (hp : 0 < y)
    (hx : x ≤ 10^22*g^6) (hy : y ≤ 10^22*h^6)
    (hd : g*h*x^2 ≤ 2200*y^2) : x^13 ≤ 10^65*y^11 := by
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    x^13 * y = x*y*(x^2)^6 := by
      rw [← Nat.pow_mul, show x^13=x*x^12 by exact Nat.pow_succ']
      ac_rfl
    _ ≤ (10^22*g^6)*(10^22*h^6)*(x^2)^6 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy)
    _ = (10^22*10^22)*(g*h*x^2)^6 := by rw [Nat.mul_pow, Nat.mul_pow g]; ac_rfl
    _ ≤ (10^22*10^22)*(2200*y^2)^6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
    _ = (10^22*10^22*2200^6)*y^12 := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
    _ ≤ 10^65*y^12 := Nat.mul_le_mul_right _ (by decide)
    _ = 10^65*y^11*y := by rw [Nat.mul_assoc, ← Nat.pow_succ]

/-- A gap between *any* two disjoint-block collisions of ratio five.
Only the earlier starts are ordered. No assumption relates the later starts. -/
theorem spacing {n m k l : Nat} (a : Five n m) (b : Five k l) (hn : n < k) :
    (n+4)^13 ≤ 10^65*(k+4)^11 := by
  obtain ⟨ha,hx⟩ := extract a
  obtain ⟨hb,hy⟩ := extract b
  have d := determinant ha hb (grow hn)
  apply combine (by omega) hx hy
  have z := zFacts n
  have w := zFacts k
  have h := Nat.pow_le_pow_left (by omega : 4 ≤ n+4) 2
  have hh := Nat.mul_le_mul_left (common n m * common k l)
    (by omega : (n+4)^2 ≤ 2*(Z (X n)).natAbs)
  rw [Nat.mul_left_comm _ 2] at hh
  unfold common at hh ⊢
  omega

/-- In the tail the next centre is at least the seventh-sixth power. -/
theorem lacunary {n m k l : Nat} (a : Five n m) (b : Five k l) (hn : n < k)
    (hx : 10^390 ≤ n+4) : (n+4)^7 ≤ (k+4)^6 := by
  have h := Nat.pow_le_pow_left (spacing a b hn) 6
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at h
  have he : (n+4)^77 ≤ (k+4)^66 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n+4 by omega)
    rw [← Nat.pow_succ']
    exact Nat.le_trans h (Nat.mul_le_mul_right _ hx)
  apply Classical.byContradiction
  intro hne
  have hl := Nat.pow_lt_pow_left (Nat.lt_of_not_ge hne) (by decide : 11 ≠ 0)
  rw [← Nat.pow_mul, ← Nat.pow_mul] at hl
  exact Nat.not_lt_of_ge he hl

/-- Phrased entirely in terms of actual LCMs and block products. -/
theorem five_of_products {n m : Nat} (h : n+7 ≤ m) (he : M m 7 = M n 7)
    (hp : P m 7 = 5*P n 7) : Five n m := by
  have hh := (exact_equation n m).mp he
  rw [hp, Nat.mul_comm 5, Nat.mul_assoc] at hh
  have pos (k : Nat) : 0 < P n k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact Nat.mul_pos ih (by omega)
  exact ⟨h, he, Nat.eq_of_mul_eq_mul_left (pos 7) hh.symm⟩

theorem product_gap (n m k l : Nat) (ha : n+7 ≤ m) (hb : k+7 ≤ l)
    (he : M m 7 = M n 7) (hf : M l 7 = M k 7)
    (hp : P m 7 = 5*P n 7) (hq : P l 7 = 5*P k 7) (hn : n < k) :
    (n+4)^13 ≤ 10^65*(k+4)^11 :=
  spacing (five_of_products ha he hp) (five_of_products hb hf hq) hn

#print axioms spacing
#print axioms lacunary
#print axioms five_of_products
#print axioms product_gap
end Seven.Gap
