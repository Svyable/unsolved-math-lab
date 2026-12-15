import FiveGrid
namespace Seven.Gap
set_option maxHeartbeats 5000000

theorem reverseLink {x y q i j : Int} (hx : 1200 ≤ x) (hy : x < y)
    (hf : F y = 5*F x) (hi : i=2 ∨ i= -2) (hj : -3 ≤ j ∧ j ≤ 3)
    (ha : q ∣ y-i) (hb : q ∣ x-j) : q^2 ≤ 4000*x := by
  have hu : 10*y ≤ 13*x := by
    apply Classical.byContradiction
    intro hn
    have h := (stripError hx hy hf).1
    have e := monoPow (by omega : 0 ≤ 13*x) (by omega : 13*x ≤ 10*y) 7
    rw [Int.mul_pow, Int.mul_pow] at e
    have := Int.pow_pos (by omega : 0 < x) (m:=7)
    omega
  have ht := tangent (by omega : -3 ≤ i ∧ i ≤ 3) ha
  have ht' := tangent hj hb
  have es : slope i = -120 := by rcases hi with rfl|rfl <;> decide
  have ej : slope j= -120 ∨ slope j= -36 ∨ slope j=48 ∨ slope j=720 := by
    have e : j= -3 ∨ j= -2 ∨ j= -1 ∨ j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [es,hf] at ht
  have u : q^2 ∣ 5*(F x-slope j*(x-j)) := Int.dvd_mul_of_dvd_right ht'
  have h1 := Int.dvd_sub u ht
  have h2 := Int.dvd_sub ht u
  rcases ej with e|e|e|e <;> rw [e] at h1 h2 <;>
    first | exact Int.le_trans (Int.le_of_dvd (by omega) h1) (by omega)
          | exact Int.le_trans (Int.le_of_dvd (by omega) h2) (by omega)

theorem reverseCap {n m d : Nat} (c : Five n m)
    (hd : d ∣ numerator (denominator n m)) (h : Chain d) :
    (d:Int)^2 ≤ 4000*X n := by
  have ha := concentrate h (by omega) (by omega) (Nat.dvd_trans hd (dividesReverse c))
  have hh : d ∣ M n 7 := by
    rw [← c.collision]
    apply Nat.dvd_trans (Nat.dvd_trans hd (dividesReverse c))
    have u := (universal m 7 _).mp (Nat.dvd_refl (M m 7))
    exact Nat.lcm_dvd (u 2 (by decide) (by decide)) (u 6 (by decide) (by decide))
  obtain ⟨j,hj,hk,hb⟩ := somewhere h 6 hh
  obtain ⟨hf,hx,hy,_⟩ := collisionData c
  have h1 : (d:Int) ∣ X n-(4-j) := by
    rw [show X n-(4-j)=((n+j:Nat):Int) by unfold X; omega]
    exact Int.ofNat_dvd.mpr hb
  have h2 : -3 ≤ (4:Int)-j ∧ (4:Int)-j ≤ 3 := by omega
  rcases ha with a|a
  · apply reverseLink hx hy hf (Or.inl rfl) h2 _ h1
    rw [show X m-2=((m+2:Nat):Int) by unfold X; omega]
    exact Int.ofNat_dvd.mpr a
  · apply reverseLink hx hy hf (Or.inr rfl) h2 _ h1
    rw [show X m- -2=((m+6:Nat):Int) by unfold X; omega]
    exact Int.ofNat_dvd.mpr a

theorem reverseWide {n m : Nat} (c : Five n m) :
    4000*X n < (numerator (denominator n m):Int) := by
  have h : hit (denominator n m) = true := (hit_iff _).mpr ⟨n,m,c,rfl⟩
  obtain ⟨hq,_,_,he⟩ := necessary h
  have hw := wide c
  have hx := (collisionData c).2.1
  let q : Int := denominator n m
  let p : Int := numerator (denominator n m)
  have hg : 0 < (scale (denominator n m):Int) := by
    simp only [scale, Int.natCast_add, Int.natCast_one]
    omega
  change 3000*X n < q at hw
  change 4000*X n < p
  apply Classical.byContradiction
  intro hn
  have t := monoPow (by omega : 0 ≤ 3*p) (by omega : 3*p ≤ 4*q) 7
  rw [Int.mul_pow,Int.mul_pow] at t
  have hu : 0 < q^5 := Int.pow_pos (by omega)
  have hl := Int.mul_le_mul_of_nonneg_right (monoPow (by decide : (0:Int) ≤ 100)
    (by omega : 100 ≤ q) 2) (Int.le_of_lt hu)
  rw [show q^2*q^5=q^7 by grind] at hl
  have hs := monoPow (by decide : (0:Int) ≤ 1) (by omega : 1 ≤ (scale (denominator n m):Int)) 2
  have ha : 0 < A q p 7 := by unfold A; omega
  have hf := Int.mul_le_mul_of_nonneg_right hs (Int.le_of_lt ha)
  change (scale (denominator n m):Int)^2*A q p 7 ≤ 1100*q^5 at he
  unfold A at hf he
  omega

theorem dual {q : Nat} (h : hit q = true) :
    Uncovered q ∧ Uncovered (numerator q) ∧ Nat.gcd q (numerator q) = 1 := by
  obtain ⟨n,m,c,rfl⟩ := (hit_iff _).mp h
  refine ⟨?_,?_,?_⟩
  · intro a b ha hb e
    rw [e,twoChains ha hb] at h
    contradiction
  · intro a b ha hb e
    have h1 := reverseCap c (by rw [e]; exact Nat.dvd_mul_right ..) ha
    have h2 := reverseCap c (by rw [e]; exact Nat.dvd_mul_left ..) hb
    have h3 := reverseWide c
    rw [e,Int.natCast_mul] at h3
    have hp := Int.pow_nonneg_of_even (m:=(a:Int)-b) (n:=2) (by decide)
    rw [show ((a:Int)-b)^2=(a:Int)^2+(b:Int)^2-2*((a:Int)*b) by grind] at hp
    omega
  · obtain ⟨hs,ht⟩ := factorZ c
    have hg : 0 < scale (denominator n m) := by unfold scale; exact Nat.succ_pos _
    have e : common n m = scale (denominator n m) *
        Nat.gcd (denominator n m) (numerator (denominator n m)) := by
      unfold common
      rw [← hs, ← ht, Int.gcd_mul_left, Int.natAbs_natCast, Int.gcd_eq_natAbs_gcd_natAbs,
        Int.natAbs_natCast, Int.natAbs_natCast]
    rw [← (reconstruction c).2] at e
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.mul_one]
    exact e.symm

def Survives (q : Nat) : Prop :=
  Uncovered q ∧ Uncovered (numerator q) ∧ Nat.gcd q (numerator q) = 1

theorem dualRemaining :
    (∀ n m, n+7 ≤ m → D (m%60) 7 = 5*D (n%60) 7 → M m 7 ≠ M n 7) ↔
      ∀ q, Survives q → hit q = false := by
  rw [ratio_five_iff]
  constructor
  · exact fun h q _ => h q
  · intro h q
    cases e : hit q with
    | false => rfl
    | true =>
      have := h q (dual e)
      exact e.symm.trans this

/-- A two-prime-power denominator and a three-cell capacity control.
The latter only models divisibility and size, without the septic. -/
theorem gridControls :
    hit (2^31*3^19) = false ∧
    Nat.lcm (Nat.lcm 101 103) 107 = 101*103*107 ∧
    (107:Nat)^2 < 101*103*107 ∧ ¬ (101*103*107:Nat) ∣ 103*107 := by
  have pr (p : Nat) (h : p=2 ∨ p=3) (d : Nat) (hd : d ∣ p) : d=1 ∨ d=p := by
    have := Nat.le_of_dvd (by omega) hd
    have e : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
    rcases h with rfl|rfl <;> rcases e with rfl|rfl|rfl|rfl <;> simp_all
  exact ⟨twoPowers 2 3 31 19 (by decide) (by decide) (pr 2 (by decide))
    (pr 3 (by decide)), by decide +kernel⟩

#print axioms reverseLink
#print axioms reverseCap
#print axioms reverseWide
#print axioms dual
#print axioms dualRemaining
#print axioms gridControls
end Seven.Gap
