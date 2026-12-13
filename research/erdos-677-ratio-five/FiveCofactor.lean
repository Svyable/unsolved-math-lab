import FiveMirrorTest
namespace Seven.Gap.Mirror
set_option maxHeartbeats 6000000

private theorem fiveFree {a : Nat} (h : ¬ 5 ∣ a) : Nat.gcd 5 a = 1 := by
  have t := Nat.gcd_dvd_left 5 a
  have u := Nat.gcd_dvd_right 5 a
  have e := Nat.le_of_dvd (by decide : 0 < 5) t
  generalize Nat.gcd 5 a = k at *
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all

private theorem cancelFive {a b : Nat} (h : ¬ 5 ∣ a) (t : 5 ∣ a*b) : 5 ∣ b := by
  have := Nat.dvd_gcd_mul_iff_dvd_mul.mpr t
  rwa [fiveFree h,Nat.one_mul] at this

private theorem residue (n : Nat) : ¬ 25 ∣ D (n%60) 7 ∧
    (5 ∣ D (n%60) 7 ↔ n%5=3 ∨ n%5=4) := by
  have t : ∀ i : Fin 60, ¬ 25 ∣ D i.val 7 ∧
      (5 ∣ D i.val 7 ↔ i.val%5=3 ∨ i.val%5=4) := by decide
  have u := t ⟨n%60,by omega⟩
  change ¬ 25 ∣ D (n%60) 7 ∧ (5 ∣ D (n%60) 7 ↔ n%60%5=3 ∨ n%60%5=4) at u
  rwa [show n%60%5=n%5 by omega] at u

private theorem factor {n m : Nat} (c : Five n m) :
    scale (denominator n m)*denominator n m = (n+2)*(n+6) ∧
    scale (denominator n m)*numerator (denominator n m) = (m+2)*(m+6) := by
  obtain ⟨a,b⟩ := factorZ c
  unfold Z X at a b
  constructor <;> apply Int.ofNat_inj.mp <;>
    simp only [Int.natCast_mul,Int.natCast_add] <;> grind

theorem fiveDivides {n m : Nat} (c : Five n m) : 5 ∣ numerator (denominator n m) := by
  have hn : ¬ 5 ∣ D (n%60) 7 := by
    intro h
    apply (residue m).1
    rw [c.ratio]
    exact Nat.mul_dvd_mul (Nat.dvd_refl 5) h
  have hm := (residue m).2.mp (by rw [c.ratio]; exact Nat.dvd_mul_right ..)
  have hn' := mt (residue n).2.mpr hn
  obtain ⟨a,b⟩ := factor c
  apply cancelFive (a:=scale (denominator n m))
  · intro h
    have v := Nat.dvd_trans h (Nat.dvd_mul_right _ (denominator n m))
    rw [a] at v
    have := cancelFive (by omega : ¬ 5 ∣ n+2) v
    omega
  · rw [b]
    rcases hm with l|l
    · exact Nat.dvd_trans (by omega : 5 ∣ m+2) (Nat.dvd_mul_right ..)
    · exact Nat.dvd_trans (by omega : 5 ∣ m+6) (Nat.dvd_mul_left ..)

/-- Product off the two distinguished rows. -/
def core (n : Nat) := (n+1)*(n+3)*(n+4)*(n+5)*(n+7)

private theorem expand (n : Nat) : F (X n) = Z (X n)*(core n:Int) := by
  unfold F Z X core
  simp only [Int.natCast_mul,Int.natCast_add]
  grind

theorem transfer {n m : Nat} (c : Five n m) :
    (numerator (denominator n m)/5)*core m = denominator n m*core n := by
  have h := (collisionData c).1
  obtain ⟨a,b⟩ := factorZ c
  have hp := Nat.mul_div_cancel' (fiveDivides c)
  have hg : 0 < (scale (denominator n m):Int) := by
    simp only [scale,Int.natCast_add,Int.natCast_one]
    omega
  rw [expand,expand,← a,← b,← hp] at h
  rw [Int.natCast_mul] at h
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul,Int.natCast_mul]
  apply Int.eq_of_mul_eq_mul_left (by omega : 5*(scale (denominator n m):Int) ≠ 0)
  grind

theorem fiveColumns {n m : Nat} (c : Five n m) :
    let q := denominator n m
    let r := numerator q / 5
    Row.FourRequired q ∧ Row.FourRequired r ∧ Nat.gcd q r = 1 ∧
      ∃ t : Nat, core m = q*t ∧ core n = r*t := by
  let q := denominator n m
  let r := numerator q / 5
  have hitq : hit q = true := (hit_iff _).mpr ⟨n,m,c,rfl⟩
  obtain ⟨ha,_,hc⟩ := bothSplit hitq
  have hp : r*5 = numerator q := Nat.div_mul_cancel (fiveDivides c)
  have he : Nat.gcd q r = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hc]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) (Nat.dvd_trans (Nat.gcd_dvd_right ..)
      (by rw [← hp]; exact Nat.dvd_mul_right ..))
  have hr : Row.FourRequired r := by
    intro a b d x y z e
    apply (padded hitq).2 a b d 5 x y z (by decide)
    exact hp.symm.trans (congrArg (fun v => v*5) e)
  have ht : r*core m=q*core n := transfer c
  have hu : q ∣ r*core m := by rw [ht]; exact Nat.dvd_mul_right ..
  have hv := Nat.dvd_gcd_mul_iff_dvd_mul.mpr hu
  rw [he,Nat.one_mul] at hv
  obtain ⟨t,h⟩ := hv
  refine ⟨ha,hr,he,t,h,?_⟩
  rw [h,Nat.mul_left_comm] at ht
  exact Nat.eq_of_mul_eq_mul_left (necessary hitq).1 ht.symm

#print axioms fiveDivides
#print axioms transfer
#print axioms fiveColumns
end Seven.Gap.Mirror
