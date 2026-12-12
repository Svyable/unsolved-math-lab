import FiveShape
namespace Seven.Gap
set_option maxHeartbeats 5000000

private def Dlt (s u : Int) (i : Nat) := u^7 - s^(7-i)*u^i
private def brick (s u : Int) (i : Nat) := s^i*u^(6-i)*(u-s)

private theorem brick_le {s u : Int} (hs : 0 < s) (hu : s < u) (i : Nat) (hi : i ≤ 6) :
    0 ≤ brick s u i ∧ brick s u i ≤ u^6*(u-s) := by
  have hp : 0 ≤ u := by omega
  have h := Int.mul_le_mul_of_nonneg_right (monoPow (by omega : 0 ≤ s) (by omega : s ≤ u) i)
    (Int.pow_nonneg hp : 0 ≤ u^(6-i))
  rw [← Int.pow_add, show i+(6-i)=6 by omega] at h
  exact ⟨Int.mul_nonneg (Int.mul_nonneg (Int.pow_nonneg (by omega)) (Int.pow_nonneg hp))
    (by omega), Int.mul_le_mul_of_nonneg_right h (by omega)⟩

private theorem increments {s u : Int} (hs : 0 < s) (hu : s < u) :
    u^6*(u-s) ≤ Dlt s u 5 ∧ 0 ≤ Dlt s u 4 ∧
    Dlt s u 3 ≤ 4*(u^6*(u-s)) ∧ Dlt s u 2 ≤ 5*(u^6*(u-s)) := by
  have e0 : Dlt s u 5 = u^6*(u-s) + brick s u 1 := by unfold Dlt brick; grind
  have e1 : Dlt s u 4 = Dlt s u 5 + brick s u 2 := by unfold Dlt brick; grind
  have e2 : Dlt s u 3 = Dlt s u 4 + brick s u 3 := by unfold Dlt brick; grind
  have e3 : Dlt s u 2 = Dlt s u 3 + brick s u 4 := by unfold Dlt brick; grind
  have h1 := brick_le hs hu 1 (by decide)
  have h2 := brick_le hs hu 2 (by decide)
  have h3 := brick_le hs hu 3 (by decide)
  have h4 := brick_le hs hu 4 (by decide)
  omega

private theorem rescale {s t u v : Int} (eq : s*v=t*u) (i : Nat) (hi : i ≤ 7) :
    s^7*A u v i = s^(7-i)*u^i*A s t i := by
  have h := congrArg (fun z : Int => z^i) eq
  change (s*v)^i=(t*u)^i at h
  rw [Int.mul_pow, Int.mul_pow] at h
  unfold A
  rw [show s^7 = s^(7-i)*s^i by rw [← Int.pow_add, show 7-i+i=7 by omega]]
  grind

private theorem scaled {s t u v : Int} (a : Point s t) (b : Point u v) (eq : s*v=t*u) :
    42*(Dlt s u 5*A s t 5) + 44*(Dlt s u 4*A s t 4) =
      465*(Dlt s u 3*A s t 3) + 900*(Dlt s u 2*A s t 2) := by
  have ha := congrArg (fun z : Int => u^7*z) (relation a)
  have hb := congrArg (fun z : Int => s^7*z) (relation b)
  have r7 := rescale eq 7 (by decide)
  have r5 := rescale eq 5 (by decide)
  have r4 := rescale eq 4 (by decide)
  have r3 := rescale eq 3 (by decide)
  have r2 := rescale eq 2 (by decide)
  unfold Dlt
  grind

/-- Distinct points cannot give the same rational approximation. -/
theorem ray {s t u v : Int} (a : Point s t) (b : Point u v) (hu : s < u) : s*v ≠ t*u := by
  intro eq
  have hs : 0 < s := Int.lt_of_lt_of_le (by decide) a.large
  obtain ⟨hf,h2,h3,h4,_⟩ := control a
  have h5 : 0 ≤ A s t 5 := by omega
  obtain ⟨d5,d4,d3,d2⟩ := increments hs hu
  have hc := scaled a b eq
  have he := Int.mul_lt_mul_of_pos_left hf
    (Int.mul_pos (Int.pow_pos (by omega : 0 < u) : 0 < u^6) (by omega : 0 < u-s))
  have k5 := Int.mul_le_mul_of_nonneg_right d5 h5
  have k4 := Int.mul_nonneg d4 h4
  have k3 := Int.mul_le_mul_of_nonneg_right d3 h3
  have k2 := Int.mul_le_mul_of_nonneg_right d2 h2
  rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.mul_assoc] at he
  rw [Int.mul_assoc, Int.mul_assoc] at k3 k2
  grind

#print axioms ray
end Seven.Gap
