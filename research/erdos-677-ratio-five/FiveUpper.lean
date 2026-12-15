import FiveLink
namespace Seven.Gap
set_option maxHeartbeats 6000000

/-- A single rational above the seventh root controls a full interval. -/
theorem cap {p q g c d Q : Int} (hq : 0 < q) (hp : q ≤ p) (hg : 0 < g)
    (ha : 0 < A q p 7) (he : g^2*A q p 7 ≤ 1100*q^5)
    (hc : 0 < c) (hd : 0 < d) (hQ : q ≤ Q)
    (h1 : 25*d^7 < c^7) (h2 : 2*(c^7-25*d^7)*Q ≤ d^6) :
    g^2*q ≤ 2200*d := by
  have hq7 : 0 < q^7 := Int.pow_pos hq
  have hd7 : 0 < d^7 := Int.pow_pos hd
  have hh : d*p < c*q := by
    apply Classical.byContradiction
    intro h
    have k := monoPow (Int.le_of_lt (Int.mul_pos hc hq)) (by omega : c*q ≤ d*p) 7
    rw [Int.mul_pow,Int.mul_pow] at k
    have u := Int.mul_lt_mul_of_pos_right h1 hq7
    have v := Int.mul_pos hd7 ha
    unfold A at v
    rw [Int.mul_sub,Int.mul_left_comm (d^7) 25] at v
    rw [Int.mul_assoc 25] at u
    omega
  have hgap : (d*q)^6 ≤ (c*q)^7-(d*p)^7 := by
    have hdp := Int.mul_pos hd hq
    have e := Int.mul_le_mul_of_nonneg_left hp (Int.le_of_lt hd)
    have h := monoPow (Int.le_of_lt hdp) e 6
    have j := Int.mul_le_mul_of_nonneg_left
      (monoPow (by omega : 0 ≤ d*p) (Int.le_of_lt hh) 6) (Int.le_of_lt (Int.mul_pos hc hq))
    have l := Int.mul_le_mul_of_nonneg_right (by omega : d*p+1 ≤ c*q)
      (Int.pow_nonneg (by omega : 0 ≤ d*p) : 0 ≤ (d*p)^6)
    rw [Int.add_mul, Int.one_mul, show d*p*(d*p)^6=(d*p)^7 by grind] at l
    rw [show c*q*(c*q)^6=(c*q)^7 by grind] at j
    omega
  have hb := Int.le_trans (Int.mul_le_mul_of_nonneg_left hQ
    (by omega : 0 ≤ 2*(c^7-25*d^7))) h2
  have hv := Int.mul_le_mul_of_nonneg_right hb (Int.pow_nonneg (Int.le_of_lt hq) : 0 ≤ q^6)
  have hj : (d*q)^6 ≤ 2*d^7*A q p 7 := by
    rw [show (c*q)^7-(d*p)^7 = (c^7-25*d^7)*q^7+d^7*A q p 7 by unfold A; grind] at hgap
    rw [Int.mul_assoc _ q, show q*q^6=q^7 by grind, ← Int.mul_pow] at hv
    rw [Int.mul_assoc] at hv ⊢
    omega
  apply Int.le_of_mul_le_mul_left _
    (Int.mul_pos (Int.pow_pos hd : 0 < d^6) (Int.pow_pos hq : 0 < q^5))
  calc
    _ = g^2*(d*q)^6 := by grind
    _ ≤ g^2*(2*d^7*A q p 7) := Int.mul_le_mul_of_nonneg_left hj (Int.pow_nonneg (by omega))
    _ = 2*d^7*(g^2*A q p 7) := by grind
    _ ≤ 2*d^7*(1100*q^5) := Int.mul_le_mul_of_nonneg_left he (by omega)
    _ = _ := by grind

private theorem shrink {q g d : Int} (hq : 0 < q)
    (h : q^3 ≤ 9200000*g) (e : g^2*q ≤ 2200*d) :
    q^7 ≤ 9200000^2*(2200*d) := by
  have hh := monoPow (Int.le_of_lt (Int.pow_pos hq)) h 2
  rw [Int.mul_pow, ← Int.pow_mul] at hh
  have hh' := Int.mul_le_mul_of_nonneg_right hh (Int.le_of_lt hq)
  rw [show q^(3*2)*q=q^7 by grind, Int.mul_assoc] at hh'
  exact Int.le_trans hh' (Int.mul_le_mul_of_nonneg_left e (by decide))

theorem noLargeLink {x q p g : Int} (hx : 1200 ≤ x) (hq : 0 < q) (hg : 0 < g)
    (hp : q ≤ p) (h2 : p ≤ 2*q) (hs : g*q=Z x)
    (ha : 0 < A q p 7) (he : g^2*A q p 7 ≤ 1100*q^5)
    (hd : g ∣ 900*A q p 2) (hl : q^2 ≤ 3000*x) : False := by
  unfold Z at hs
  have hx2 := monoPow (by decide : (0:Int) ≤ 1200) hx 2
  have hq2 : 0 < q^2 := Int.pow_pos hq
  have hq4 := monoPow (Int.le_of_lt hq2) hl 2
  rw [Int.mul_pow, ← Int.pow_mul] at hq4
  have h3 : q^3 ≤ 9200000*g := by
    apply Int.le_of_mul_le_mul_right _ hq
    rw [show q^3*q=q^(2*2) by grind,Int.mul_assoc]
    omega
  have hv := monoPow (by omega : 0 ≤ p) h2 2
  rw [Int.mul_pow] at hv
  unfold A at hd
  have hpp : 0 ≤ p^2 := Int.pow_nonneg (by omega)
  have hgd := Int.le_of_dvd (by omega) hd
  have hQ : q ≤ 210000000000 := by
    apply Int.le_of_mul_le_mul_right _ hq2
    rw [show q*q^2=q^3 by grind]
    omega
  have hu := cap hq hp hg ha he (by decide : (0:Int)<10488621994078)
    (by decide : (0:Int)<6622358970695) hQ (by decide +kernel) (by decide +kernel)
  have h7 := shrink hq h3 hu
  have bound : q ≤ 30000 := by
    apply Classical.byContradiction
    intro hn
    have := monoPow (by decide : (0:Int) ≤ 30000) (by omega : 30000 ≤ q) 7
    omega
  have hk := cap hq hp hg ha he (by decide : (0:Int)<147924)
    (by decide : (0:Int)<93397) bound (by decide +kernel) (by decide +kernel)
  have hk7 := shrink hq h3 hk
  have last : q ≤ 2000 := by
    apply Classical.byContradiction
    intro hn
    have := monoPow (by decide : (0:Int) ≤ 2000) (by omega : 2000 ≤ q) 7
    omega
  have lower := monoPow (by decide : (0:Int) ≤ 1400000) (by omega : 1400000 ≤ g*q) 2
  have upper := Int.mul_le_mul_of_nonneg_right hk (Int.le_of_lt hq)
  rw [show g^2*q*q=(g*q)^2 by grind, Int.mul_assoc] at upper
  omega

#print axioms cap
#print axioms noLargeLink
end Seven.Gap
