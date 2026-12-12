import FiveUpper
namespace Seven.Gap
set_option maxHeartbeats 6000000

private theorem castP (n : Nat) : (P n 7 : Int) = F (X n) := by
  simp only [P, Int.natCast_mul, Int.natCast_add, Int.natCast_zero, Int.natCast_one]
  unfold F X
  grind

theorem collisionData {n m : Nat} (c : Five n m) :
    F (X m) = 5*F (X n) ∧ 1200 ≤ X n ∧ X n < X m ∧ X m ≤ 2*X n := by
  have h := (exact_equation n m).mp c.collision
  rw [c.ratio, ← Nat.mul_assoc, Nat.mul_comm (P n 7) 5] at h
  have d := (residue_table ⟨n%60,by omega⟩).2
  change D (n%60) 7 ∣ 720 at d
  have hpos : 0 < D (n%60) 7 := by
    apply Classical.byContradiction
    intro h0
    rw [show D (n%60) 7 = 0 by omega] at d
    exact (by decide : ¬ 0 ∣ (720:Nat)) d
  have hp := Nat.eq_of_mul_eq_mul_right hpos h
  have hn : 1200 ≤ n := Nat.le_of_not_lt (fun hn => smallBlocks n m hn hp)
  have hf : F (X m) = 5*F (X n) := by
    rw [← castP, ← castP, hp, Int.natCast_mul]; rfl
  have hy : X n + 7 ≤ X m := by have := c.disjoint; unfold X; omega
  exact ⟨hf, by unfold X; omega, by omega, (shape (by unfold X; omega) hy hf).2⟩

theorem factorZ {n m : Nat} (c : Five n m) :
    (scale (denominator n m):Int)*denominator n m = Z (X n) ∧
    (scale (denominator n m):Int)*numerator (denominator n m) = Z (X m) := by
  let g : Int := common n m
  let u := Z (X n)/g
  let v := Z (X m)/g
  have ha := (extract c).1
  have hg : 0 < g := by
    have := ha.large
    have hp := Int.gcd_pos_of_ne_zero_left (Z (X m)) (by omega : Z (X n) ≠ 0)
    unfold g common
    omega
  have he : g*u = Z (X n) := Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_left ..)
  have hf : g*v = Z (X m) := Int.mul_ediv_cancel_of_dvd (Int.gcd_dvd_right ..)
  have hb : Point (g*u) (g*v) := by rw [he,hf]; exact ha
  have hu : 0 ≤ u := Int.ediv_nonneg (by have := ha.large; omega) (by omega)
  obtain ⟨hp,hs⟩ := recover hg hb
  change (scale u.toNat:Int)*u.toNat = _ ∧ (scale u.toNat:Int)*numerator u.toNat = _
  rw [hs,hp,Int.toNat_of_nonneg hu]
  exact ⟨he,hf⟩

/-- Every entire denominator is too big to fit a single shared position. -/
theorem exceeds {n m : Nat} (c : Five n m) :
    3000*X n < (denominator n m : Int)^2 := by
  have h : hit (denominator n m) = true := (hit_iff _).mpr ⟨n,m,c,rfl⟩
  obtain ⟨hq,_,ha,he⟩ := necessary h
  obtain ⟨hs,ht⟩ := factorZ c
  have a := (extract c).1
  have hgt := a.gt
  have hcl := a.close
  have hg : 0 < (scale (denominator n m):Int) := by
    simp only [scale, Int.natCast_add, Int.natCast_one]
    omega
  have hp : (denominator n m:Int) ≤ numerator (denominator n m) := by
    apply Int.le_of_mul_le_mul_left _ hg
    omega
  have h2 : (numerator (denominator n m):Int) ≤ 2*denominator n m := by
    apply Int.le_of_mul_le_mul_left _ hg
    rw [Int.mul_left_comm _ 2]
    omega
  apply Int.lt_of_not_ge
  exact noLargeLink (collisionData c).2.1 (by omega) hg hp h2 hs ha he (scale_divides h)

theorem noSingleLink {n m : Nat} (c : Five n m) (i j : Int)
    (hi : i=2 ∨ i= -2) (hj : -3 ≤ j ∧ j ≤ 3)
    (a : (denominator n m:Int) ∣ X n-i) (b : (denominator n m:Int) ∣ X m-j) : False := by
  obtain ⟨hf,hx,hy,hu⟩ := collisionData c
  exact Int.not_le_of_gt (exceeds c) (link hx hy hu hf hi hj a b)

theorem pairParity {n m : Nat} (c : Five n m) : n%2=0 ↔ m%2=0 := by
    have test : ∀ i : Fin 60, i.val%2=0 ↔ D i.val 7 % 16 ≠ 0 := by decide
    have a := test ⟨n%60, by omega⟩
    have b := test ⟨m%60, by omega⟩
    change (n%60)%2=0 ↔ D (n%60) 7 % 16 ≠ 0 at a
    change (m%60)%2=0 ↔ D (m%60) 7 % 16 ≠ 0 at b
    rw [c.ratio] at b
    omega

theorem splitPair {n m q : Nat} (parity : n%2=0 → m%2=0)
    (hs : (common n m : Int)*q = Z (X n)) : q ∣ Nat.lcm (n+2) (n+6) := by
  let d := Nat.gcd (n+2) (n+6)
  have h1 : d ∣ n+2 := Nat.gcd_dvd_left ..
  have h2 : d ∣ n+6 := Nat.gcd_dvd_right ..
  have h4 : d ∣ 4 := by
    have h := Nat.dvd_sub h2 h1
    rwa [show n+6-(n+2)=4 by omega] at h
  have hc : d ∣ common n m := by
    apply Int.dvd_gcd
    · rw [show Z (X n) = ((n+2:Nat):Int)*(n+6:Nat) by
        simp only [Int.natCast_add]; unfold Z X; grind]
      exact Int.dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr h1)
    · by_cases e : n%2=0
      · have he := parity e
        obtain ⟨v,hv⟩ : (2:Int) ∣ X m := by unfold X; omega
        apply Int.dvd_trans (Int.ofNat_dvd.mpr h4)
        refine ⟨v^2-1, ?_⟩
        unfold Z
        rw [hv]; grind
      · have hd := Nat.le_of_dvd (by decide : 0 < 4) h4
        have : d=1 := by
          have h : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 := by omega
          rcases h with h|h|h|h|h <;> rw [h] at h1 h4 <;> omega
        rw [this]; exact Int.one_dvd _
  have he : common n m * q = (n+2)*(n+6) := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_mul,hs,Int.natCast_mul,Int.natCast_add,Int.natCast_add]
    unfold Z X; grind
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left (n+6) (by omega : 0 < n+2))
  rw [Nat.gcd_mul_lcm, ← he]
  exact Nat.mul_dvd_mul_right hc _

theorem dividesPair {n m : Nat} (c : Five n m) :
    denominator n m ∣ Nat.lcm (n+2) (n+6) := by
  have hs := (factorZ c).1
  rw [(reconstruction c).2] at hs
  exact splitPair (pairParity c).mp hs

theorem dividesReverse {n m : Nat} (c : Five n m) :
    numerator (denominator n m) ∣ Nat.lcm (m+2) (m+6) := by
  have hs := (factorZ c).2
  rw [(reconstruction c).2, show common n m=common m n by unfold common; rw [Int.gcd_comm]] at hs
  exact splitPair (pairParity c).mpr hs

#print axioms pairParity
#print axioms splitPair
#print axioms dividesReverse
#print axioms collisionData
#print axioms factorZ
#print axioms exceeds
#print axioms noSingleLink
#print axioms dividesPair
end Seven.Gap
