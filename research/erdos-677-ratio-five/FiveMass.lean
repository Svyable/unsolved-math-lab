import FiveAll
namespace Seven.Gap.All
open Mirror
set_option maxHeartbeats 6000000

/-- Restrict a product cover to the divisor in the actual LCM. -/
theorem budget {n m : Nat} (c : Five n m) (L : List Nat)
    (chains : ∀ d ∈ L, Chain d) {a : Nat} (ha : a ∣ M n 7) (h : a ∣ L.prod) :
    a^2 ≤ (5000*(n+4))^L.length := by
  induction L generalizing a with
  | nil =>
    have := Nat.eq_one_of_dvd_one (show a ∣ 1 from h)
    simp [this]
  | cons d L ih =>
    rw [List.prod_cons] at h
    obtain ⟨s,t,hs,ht,rfl⟩ := Nat.dvd_mul.mp h
    have cs : Chain s := fun i j u v => chains d (by simp) i j
      (Nat.dvd_trans u hs) (Nat.dvd_trans v hs)
    have u := chainBound c (Nat.dvd_trans (Nat.dvd_mul_right s t) ha) cs
    have v := ih (fun e he => chains e (by simp [he])) (Nat.dvd_trans (Nat.dvd_mul_left t s) ha) ht
    rw [List.length_cons,Nat.pow_succ _ L.length,Nat.mul_pow,Nat.mul_comm (s^2) (t^2)]
    exact Nat.mul_le_mul v u

private theorem coreLower {n : Nat} (hn : 1200 ≤ n+4) : (n+4)^5 ≤ 2*core n := by
  have b : (n+1)^5 ≤ core n := by
    rw [show (n+1)^5=(n+1)*(n+1)*(n+1)*(n+1)*(n+1) by grind]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.le_refl _) (by omega)) (by omega)) (by omega)) (by omega)
  have h := Nat.pow_le_pow_left (by omega : 10*(n+4) ≤ 11*(n+1)) 5
  rw [Nat.mul_pow,Nat.mul_pow] at h
  omega

/-- The part of the five-column multiplier retained by the common LCM. -/
def retained (n u : Nat) := Nat.gcd u (M n 7)

theorem mass {n m u : Nat} (c : Five n m) (hu : core n = numerator (denominator n m)*u) :
    scale (denominator n m)*(n+4)^3 ≤ 1152*retained n u := by
  have hd : D n 7 ∣ 144 := by
    have t := (residue_table ⟨m%60,by omega⟩).2
    change D (m%60) 7 ∣ 720 at t
    rw [c.ratio,← mod60] at t
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<5) t
  have div : u ∣ M n 7*144 := by
    have a : core n ∣ P n 7 := by
      refine ⟨(n+2)*(n+6),?_⟩
      unfold core
      simp only [P]
      grind
    rw [hu,correction,Nat.mul_comm (D n 7)] at a
    exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_trans a (Nat.mul_dvd_mul_left _ hd))
  have b : u ≤ retained n u*144 := by
    have p : 0 < u := by
      have j : 0 < core n := by unfold core; repeat first | apply Nat.mul_pos | omega
      rw [hu] at j
      exact Nat.pos_of_mul_pos_left j
    exact Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ p) (by decide))
      (Nat.dvd_gcd_mul_iff_dvd_mul.mpr div)
  obtain ⟨_,hx,_,hy⟩ := collisionData c
  unfold X at hx hy
  have h := (factorZ c).2
  have e : scale (denominator n m)*numerator (denominator n m) ≤ (2*(n+4))^2 := by
    have w := Nat.pow_le_pow_left (by omega : m+4 ≤ 2*(n+4)) 2
    unfold Z X at h
    rw [← Int.natCast_mul, show (m:Int)+4=((m+4:Nat):Int) by omega,← Int.natCast_pow] at h
    omega
  have v := Nat.mul_le_mul_left (scale (denominator n m)) (coreLower (by omega : 1200 ≤ n+4))
  rw [hu] at v
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0<n+4) : 0<(n+4)^2)
  calc
    _ = scale (denominator n m)*(n+4)^5 := by grind
    _ ≤ _ := v
    _ = 2*((scale (denominator n m)*numerator (denominator n m))*u) := by ac_rfl
    _ ≤ 2*((2*(n+4))^2*(retained n u*144)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul e b)
    _ = _ := by grind

theorem six {n m u : Nat} (c : Five n m) (hu : core n = numerator (denominator n m)*u)
    (L : List Nat) (chains : ∀ d ∈ L, Chain d) (h : retained n u ∣ L.prod) :
    6 ≤ L.length ∧ (L.length ≤ 6 → scale (denominator n m) ≤ 144000000000000) := by
  have hb : (retained n u)^2 ≤ (5000*(n+4))^L.length := budget c L chains (Nat.gcd_dvd_right ..) h
  have hm := Nat.pow_le_pow_left (mass c hu) 2
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,show 3*2=6 by decide] at hm
  have hs : 1 ≤ scale (denominator n m) := by unfold scale; exact Nat.succ_pos _
  obtain ⟨hf,hx,hy,_⟩ := collisionData c
  have e := largeCenter hx hy hf
  unfold X at e
  have h1 : 0 < 5000*(n+4) := by omega
  constructor
  · apply Classical.byContradiction
    intro hn
    have b := Nat.le_trans hb (Nat.pow_le_pow_right h1 (by omega : L.length ≤ 5))
    rw [Nat.mul_pow] at b
    have a := Nat.mul_le_mul_right ((n+4)^6) (Nat.pow_le_pow_left hs 2)
    have t := Nat.mul_le_mul_right ((n+4)^5) (by omega : 10^30 ≤ n+4)
    rw [show (n+4)*(n+4)^5=(n+4)^6 by grind] at t
    have := Nat.pow_pos (by omega : 0<n+4) (n:=5)
    omega
  · intro hl
    have b := Nat.le_trans hb (Nat.pow_le_pow_right h1 hl)
    rw [Nat.mul_pow] at b
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0<n+4) : 0<(n+4)^6)
    omega

theorem multiplier {n m : Nat} (c : Five n m) :
    ∃ u, core n = numerator (denominator n m)*u ∧ core m = 5*denominator n m*u ∧
    ∀ L : List Nat, (∀ d ∈ L, Chain d) → u ∣ L.prod →
      6 ≤ L.length ∧ (L.length ≤ 6 → scale (denominator n m) ≤ 144000000000000) := by
  obtain ⟨u,hu,hv⟩ := sharedFive c
  exact ⟨u,hu,hv,fun L hc hd => six c hu L hc (Nat.dvd_trans (Nat.gcd_dvd_left ..) hd)⟩

#print axioms budget
#print axioms mass
#print axioms six
#print axioms multiplier
end Seven.Gap.All
