import FiveRowBounds
import FiveDescent
namespace Seven.Gap.Row
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 2000

private theorem heightCap {x h : Int} (hx : 0 < x) (hh : 0 < h)
    (e : x ≤ 10^7*h^2) (f : h^13 ≤ 10^150*x^6) : x ≤ 10^391 := by
  have j := monoPow (Int.le_of_lt hx) e 6
  have t := Int.le_trans f (Int.mul_le_mul_of_nonneg_left j (by decide : (0:Int) ≤ 10^150))
  have u : h ≤ 10^192 := by
    apply Int.le_of_mul_le_mul_right _ (Int.pow_pos hh : 0 < h^12)
    rw [show h*h^12=h^13 by grind]
    rw [show 10^150*(10^7*h^2)^6=10^192*h^12 by grind] at t
    exact t
  have := monoPow (Int.le_of_lt hh) u 2
  rw [show ((10:Int)^192)^2=10^384 by decide +kernel] at this
  omega

theorem bill {x g d i : Int} (hx : 1200 ≤ x) (hg : 0 < g) (hd : 0 < d)
    (hi : i=2 ∨ i= -2) (hb : d^2 ≤ 576000*x)
    (hv : (x-i)*(x+i) ∣ g*((x+i)^2*d)) :
    x ≤ 10^7*((Int.gcd (x-i) g : Int)^2) := by
  have u : x-i ∣ g*((x+i)*d) := by
    apply Int.dvd_of_mul_dvd_mul_right (by omega : x+i ≠ 0)
    rw [show g*((x+i)*d)*(x+i)=g*((x+i)^2*d) by grind]
    exact hv
  have v := Int.dvd_sub u (Int.dvd_mul_right (x-i) (g*d))
  rw [show g*((x+i)*d)-(x-i)*(g*d)=g*((2*i)*d) by grind] at v
  have hs : x-i ∣ g*(4*d) := by
    rcases hi with rfl|rfl
    · exact v
    · rw [show g*((2*(-2))*d) = -(g*(4*d)) by grind] at v
      exact Int.dvd_neg.mp v
  let h : Int := Int.gcd (x-i) g
  have hp : 0 < h := Int.ofNat_lt.mpr (Int.gcd_pos_of_ne_zero_right _ (by omega : g ≠ 0))
  have hle := Int.le_of_dvd (Int.mul_pos hp (Int.mul_pos (by decide : (0:Int)<4) hd))
    (Int.dvd_gcd_mul_iff_dvd_mul.mpr hs)
  rw [Int.mul_left_comm h 4] at hle
  have hsq := monoPow (by omega : 0 ≤ 100*x) (by omega : 100*x ≤ 404*(h*d)) 2
  rw [Int.mul_pow, Int.mul_pow, Int.mul_pow] at hsq
  have j := Int.mul_le_mul_of_nonneg_left hb (Int.pow_nonneg (Int.le_of_lt hp) : 0 ≤ h^2)
  rw [Int.mul_left_comm _ 576000] at j
  change x ≤ 10^7*h^2
  apply Int.le_of_mul_le_mul_right _ (by omega : 0 < x)
  rw [show x*x=x^2 by grind, Int.mul_assoc]
  have : 0 < h^2*x := Int.mul_pos (Int.pow_pos hp) (by omega)
  omega

theorem impossible {n m : Nat} (c : Five n m) {h : Int}
    (hh : 0 < h) (hd : h ∣ (scale (denominator n m):Int))
    (e : X n ≤ 10^7*h^2) (f : h^13 ≤ 10^150*(X n)^6) : False := by
  obtain ⟨hf,hx,hy,hu⟩ := collisionData c
  have hf' := farther hx hy hf
  let g : Int := scale (denominator n m)
  have hg : 0 < g := by simp only [g,scale,Int.natCast_add,Int.natCast_one]; omega
  obtain ⟨hs,ht⟩ := factorZ c
  have hge := Int.le_of_dvd hg (hd)
  have hsq := monoPow (Int.le_of_lt hh) hge 2
  have hq := (hit_iff _).mpr ⟨n,m,c,rfl⟩
  obtain ⟨hq',_,ha,he⟩ := necessary hq
  have hp : (denominator n m:Int) ≤ numerator (denominator n m) := by
    apply Int.le_of_mul_le_mul_left _ hg
    unfold g
    rw [hs,ht]
    exact Int.le_of_lt (extract c).1.gt
  exact descent hf' (Int.ofNat_lt.mpr hq') hg hp hs ha he
    (Int.le_trans e (Int.mul_le_mul_of_nonneg_left hsq (by decide)))
    (heightCap (by omega) hh e f)

/-- A whole group of small factors is excluded even without a column assignment. -/
theorem noSmallCover {n m d : Nat} (c : Five n m) (i : Int) (hi : i=2 ∨ i= -2)
    (hd : 0 < d) (hd' : (d:Int)^2 ≤ 576000*X n)
    (hc : (denominator n m:Int) ∣ (X n+i)^2*d) : False := by
  obtain ⟨hf,hx,hy,hu⟩ := collisionData c
  let g : Int := scale (denominator n m)
  let h : Int := Int.gcd (X n-i) g
  have hg : 0 < g := by simp only [g,scale,Int.natCast_add,Int.natCast_one]; omega
  have hh : 0 < h := Int.ofNat_lt.mpr (Int.gcd_pos_of_ne_zero_right _ (by omega : g ≠ 0))
  obtain ⟨hs,ht⟩ := factorZ c
  have hv : (X n-i)*(X n+i) ∣ g*((X n+i)^2*d) := by
    apply Int.dvd_trans _ (Int.mul_dvd_mul_left g hc)
    unfold g
    rw [hs, show Z (X n) = (X n-i)*(X n+i) by unfold Z; rcases hi with rfl|rfl <;> grind]
    exact Int.dvd_refl _
  have e := bill hx hg (Int.ofNat_lt.mpr hd) hi hd' hv
  have ht' : h ∣ Z (X m) := by
    rw [← ht]
    exact Int.dvd_mul_of_dvd_left (Int.gcd_dvd_right ..)
  have := farther hx hy hf
  have f := rowHeight (by omega : 100000000 < X n) hy hu hf hi
    (Int.gcd_dvd_left ..) ht'
  exact impossible c hh (Int.gcd_dvd_right ..) e f

theorem noRowCover {n m d : Nat} (c : Five n m) (i : Int) (hi : i=2 ∨ i= -2)
    (hd : 0 < d) (hd' : Linked n m d)
    (hc : (denominator n m:Int) ∣ (X n+i)^2*d) : False := by
  have hx := (collisionData c).2.1
  have := cellCap c hd'
  exact noSmallCover c i hi hd (by omega) hc

#print axioms noSmallCover
#print axioms noRowCover
end Seven.Gap.Row
