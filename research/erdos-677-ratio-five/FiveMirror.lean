import FiveBoth
import FiveMirrorBounds
namespace Seven.Gap.Mirror
set_option maxHeartbeats 5000000

theorem cone {x y : Int} (hx : 1200 ≤ x) (hy : x < y) (hf : F y = 5*F x) :
    5*x ≤ 4*y ∧ 3*y ≤ 4*x := by
  obtain ⟨ha,hb⟩ := stripError hx hy hf
  have h5 := Int.pow_pos (by omega : 0 < x) (m:=5)
  have h7 := Int.pow_pos (by omega : 0 < x) (m:=7)
  constructor
  · apply Classical.byContradiction
    intro hn
    have h := monoPow (by omega : 0 ≤ 4*y) (by omega : 4*y ≤ 5*x) 7
    rw [Int.mul_pow,Int.mul_pow] at h
    have t := Int.mul_le_mul_of_nonneg_right (monoPow (by decide : (0:Int) ≤ 1200)
      hx 2) (Int.le_of_lt h5)
    rw [show x^2*x^5=x^7 by grind] at t
    omega
  · apply Classical.byContradiction
    intro hn
    have h := monoPow (by omega : 0 ≤ 4*x) (by omega : 4*x ≤ 3*y) 7
    rw [Int.mul_pow,Int.mul_pow] at h
    omega

theorem noSmallCover {n m d : Nat} (c : Five n m) (i : Int) (hi : i=2 ∨ i= -2)
    (hd : 0 < d) (hb : (d:Int)^2 ≤ 576000*X n)
    (hc : (numerator (denominator n m):Int) ∣ (X m+i)^2*d) : False := by
  obtain ⟨hf,hx,hy,_⟩ := collisionData c
  obtain ⟨lo,up⟩ := cone hx hy hf
  have := farther hx hy hf
  let g : Int := scale (denominator n m)
  let h : Int := Int.gcd (X m-i) g
  have hg : 0 < g := by simp only [g,scale,Int.natCast_add,Int.natCast_one]; omega
  have hh : 0 < h := Int.ofNat_lt.mpr (Int.gcd_pos_of_ne_zero_right _ (by omega : g ≠ 0))
  obtain ⟨hs,ht⟩ := factorZ c
  have hv : (X m-i)*(X m+i) ∣ g*((X m+i)^2*d) := by
    apply Int.dvd_trans _ (Int.mul_dvd_mul_left g hc)
    unfold g
    rw [ht, show Z (X m) = (X m-i)*(X m+i) by unfold Z; rcases hi with rfl|rfl <;> grind]
    exact Int.dvd_refl _
  have e := Row.bill (by omega : 1200 ≤ X m) hg (Int.ofNat_lt.mpr hd) hi (by omega) hv
  have hs' : h ∣ Z (X n) := by
    rw [← hs]
    exact Int.dvd_mul_of_dvd_left (Int.gcd_dvd_right ..)
  have f := rowHeight (by omega : 100000000 < X n) lo up hf hi
    (Int.gcd_dvd_left ..) hs'
  exact Row.impossible c hh (Int.gcd_dvd_right ..) (Int.le_trans (Int.le_of_lt hy) e) f

#print axioms cone
#print axioms noSmallCover
end Seven.Gap.Mirror
