import FiveTest
namespace Seven.Gap
set_option maxHeartbeats 4000000

private theorem push {x q g : Nat} (hg : 0 < g) (hx : x ≤ 10^22*g^6)
    (he : g*q ≤ x^2) : q ≤ 10^44*g^11 := by
  apply Nat.le_of_mul_le_mul_left _ hg
  calc
    _ ≤ x^2 := he
    _ ≤ (10^22*g^6)^2 := Nat.pow_le_pow_left hx _
    _ = g*(10^44*g^11) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_left_comm g, ← Nat.pow_succ']

/-- A simultaneous size and approximation filter, before testing squares. -/
theorem necessary {q : Nat} (h : hit q = true) :
    0 < q ∧ q ≤ 10^44 * scale q ^ 11 ∧
    0 < A q (numerator q) 7 ∧ (scale q:Int)^2 * A q (numerator q) 7 ≤ 1100*(q:Int)^5 := by
  obtain ⟨n,m,c,rfl⟩ := (hit_iff q).mp h
  let g : Int := common n m
  let u := Z (X n)/g
  let v := Z (X m)/g
  obtain ⟨ha,hx⟩ := extract c
  have hg0 := Int.gcd_pos_of_ne_zero_left (Z (X m)) (by have := ha.large; omega : Z (X n) ≠ 0)
  change 0 < common n m at hg0
  have hg : 0 < g := Int.ofNat_lt.mpr hg0
  have he : g*u = Z (X n) := Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_left ..)
  have hf : g*v = Z (X m) := Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_right ..)
  have hb : Point (g*u) (g*v) := by rw [he,hf]; exact ha
  have hu : 0 < u := Int.ediv_pos_of_pos_of_dvd (by have := ha.large; omega)
    (by omega : 0 ≤ g) (Int.gcd_dvd_left ..)
  obtain ⟨hp,hs⟩ := recover hg hb
  change 0 < u.toNat ∧ u.toNat ≤ 10^44 * scale u.toNat ^ 11 ∧ _
  refine ⟨by omega, ?_, ?_⟩
  · change (scale u.toNat:Int) = (common n m:Int) at hs
    rw [Int.ofNat_inj.mp hs]
    apply push hg0 hx
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul, Int.toNat_of_nonneg (Int.le_of_lt hu), Int.natCast_pow,
      Int.natCast_add]
    change g*u ≤ X n ^ 2
    rw [he]
    unfold Z
    omega
  · change 0 < A u.toNat (numerator u.toNat) 7 ∧
      (scale u.toNat:Int)^2*A u.toNat (numerator u.toNat) 7 ≤ 1100*(u.toNat:Int)^5
    rw [hs, hp, Int.toNat_of_nonneg (Int.le_of_lt hu)]
    have hi := (round hg hb).1
    refine ⟨by unfold A; omega, ?_⟩
    have ht := (control hb).2.2.2.2.2
    apply Int.le_of_mul_le_mul_left _ (Int.pow_pos hg : 0 < g^5)
    calc
      _ = A (g*u) (g*v) 7 := by unfold A; grind
      _ ≤ 1100*(g*u)^5 := ht
      _ = _ := by grind

#print axioms necessary
end Seven.Gap
