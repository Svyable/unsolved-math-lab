/-
All primitive rays in the q=3 reverse-Tong problem.
Three elementary Aurifeuilian identities (square classes 2,3,6), a fresh-factor
lemma, and a same-order exclusion. The infinite set may depend on the ray.
-/
import FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.PowModTotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos649AllRays

inductive Kind
  | two | three | six

def D : Kind → ℕ
  | .two => 2
  | .three => 3
  | .six => 6

def d : Kind → ℕ
  | .two => 4
  | .three => 6
  | .six => 12

def X (k : Kind) (t : ℕ) : ℕ := D k * (t + 1)^2

-- Positive-coefficient expansions of the two Aurifeuilian factors at s=t+1.
def A : Kind → ℕ → ℕ
  | .two, t => 2*t^2 + 2*t + 1
  | .three, t => 3*t^2 + 3*t + 1
  | .six, t => 36*t^4 + 108*t^3 + 126*t^2 + 66*t + 13

def B : Kind → ℕ → ℕ
  | .two, t => 2*t^2 + 6*t + 5
  | .three, t => 3*t^2 + 9*t + 7
  | .six, t => 36*t^4 + 180*t^3 + 342*t^2 + 294*t + 97

def C {R : Type*} [Ring R] : Kind → R → R
  | .two, z => z^2 + 1
  | .three, z => z^2 - z + 1
  | .six, z => z^4 - z^2 + 1

theorem degree_pos (k : Kind) : 0 < d k := by cases k <;> decide

theorem base_ge_two (k : Kind) (t : ℕ) : 2 ≤ X k t := by
  have hs : 1 ≤ (t+1)^2 := one_le_pow₀ (by omega : 1 ≤ t+1)
  have hk : 2 ≤ D k := by cases k <;> decide
  unfold X
  calc
    2 ≤ D k := hk
    _ = D k * 1 := by rw [mul_one]
    _ ≤ D k * (t+1)^2 := Nat.mul_le_mul_left _ hs

theorem factor_positive (k : Kind) (t : ℕ) : 0 < A k t ∧ 0 < B k t := by
  cases k <;> simp only [A, B] <;> omega

theorem factors_grow (k : Kind) {t T : ℕ} (h : t < T) :
    A k t < A k T ∧ B k t < B k T := by
  have h2 := Nat.pow_le_pow_left h.le 2
  have h3 := Nat.pow_le_pow_left h.le 3
  have h4 := Nat.pow_le_pow_left h.le 4
  cases k <;> simp only [A, B] <;> omega

theorem split_identity (k : Kind) (t : ℕ) (R : Type*) [CommRing R] :
    (A k t : R) * (B k t : R) = C k (X k t : R) := by
  cases k <;>
    simp only [A, B, C, X, D, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one] <;> ring

theorem cyclo_annihilates (k : Kind) (R : Type*) [CommRing R] (z : R)
    (h : C k z = 0) : z ^ d k = 1 := by
  cases k
  · simp only [C, d] at h ⊢
    linear_combination (z^2-1)*h
  · simp only [C, d] at h ⊢
    linear_combination (z+1)*(z^3-1)*h
  · simp only [C, d] at h ⊢
    linear_combination (z^2+1)*(z^6-1)*h

theorem predecessor_one_iff (r x e : ℕ) (hx : 1 ≤ x) :
    r ∣ x^e-1 ↔ (x : ZMod r)^e = 1 := by
  have h : 1 ≤ x^e := one_le_pow₀ hx
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h, Nat.cast_pow, Nat.cast_one, sub_eq_zero]

theorem old_factors_divide (k : Kind) (t : ℕ) :
    A k t ∣ X k t ^ d k - 1 ∧ B k t ∣ X k t ^ d k - 1 := by
  have hx := (by decide : 1 ≤ 2).trans (base_ge_two k t)
  constructor
  · apply (predecessor_one_iff (A k t) _ _ hx).mpr
    apply cyclo_annihilates k
    rw [← split_identity, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl (A k t)), zero_mul]
  · apply (predecessor_one_iff (B k t) _ _ hx).mpr
    apply cyclo_annihilates k
    rw [← split_identity, (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl (B k t)), mul_zero]

/-- New prime outside the entire old divisor supply, not just outside one factor. -/
theorem fresh_factor {R a f : ℕ} (had : a ∣ R)
    (hgt : a < f) (hm : a ≡ f [MOD R^2]) :
    ∃ p : ℕ, p.Prime ∧ p ∣ f ∧ ¬ p ∣ R := by
  obtain ⟨k,hk⟩ := had
  obtain ⟨j,hj⟩ := hm.dvd'
  let w := 1 + R*k*j
  have hf : f = a*w := by
    calc
      f = a + R^2*j := by omega
      _ = a*w := by dsimp [w]; rw [hk]; ring
  have hw : w ≠ 1 := by
    intro he
    rw [he, mul_one] at hf
    omega
  obtain ⟨p,hp,hpw⟩ := Nat.exists_prime_and_dvd hw
  refine ⟨p,hp,?_,?_⟩
  · rw [hf]; exact dvd_mul_of_dvd_right hpw a
  · intro hpr
    have hterm : p ∣ R*k*j := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpr k) j
    have hsub := Nat.dvd_sub hpw hterm
    have he : w - R*k*j = 1 := by dsimp [w]; omega
    rw [he] at hsub
    exact hp.not_dvd_one hsub

theorem root_order_six {r : ℕ} [Fact r.Prime] (z : ZMod r)
    (h2 : (2 : ZMod r) ≠ 0) (h3 : (3 : ZMod r) ≠ 0)
    (h : z^2-z+1 = 0) : orderOf z = 6 := by
  have hcube : z^3 = -1 := by linear_combination (z+1)*h
  have h6 : z^6 = 1 := by rw [show 6=3*2 by decide,pow_mul,hcube,neg_one_sq]
  have hd := orderOf_dvd_of_pow_eq_one h6
  have h2p : z^2 ≠ 1 := by
    intro he
    have hz : z = 2 := by linear_combination he-h
    rw [hz] at he
    apply h3
    linear_combination he
  have h3p : z^3 ≠ 1 := by
    intro he
    apply h2
    linear_combination hcube-he
  have hcases : ∀ n ≤ 6, n ∣ 6 → n ≠ 6 → n ∣ 2 ∨ n ∣ 3 := by decide +kernel
  by_contra hn
  rcases hcases _ (Nat.le_of_dvd (by decide) hd) hd hn with h | h
  · exact h2p (orderOf_dvd_iff_pow_eq_one.mp h)
  · exact h3p (orderOf_dvd_iff_pow_eq_one.mp h)

theorem root_exact_order (k : Kind) {r : ℕ} [Fact r.Prime] (z : ZMod r)
    (h2 : (2 : ZMod r) ≠ 0) (h3 : (3 : ZMod r) ≠ 0)
    (h : C k z = 0) : orderOf z = d k := by
  cases k
  · have h4 := cyclo_annihilates Kind.two _ z h
    have hd : orderOf z ∣ 4 := orderOf_dvd_of_pow_eq_one h4
    have hno : z^2 ≠ 1 := by
      intro he
      apply h2
      change z^2+1=0 at h
      linear_combination h-he
    have hcases : ∀ n ≤ 4, n ∣ 4 → n ≠ 4 → n ∣ 2 := by decide +kernel
    change orderOf z = 4
    by_contra hn
    exact hno (orderOf_dvd_iff_pow_eq_one.mp
      (hcases _ (Nat.le_of_dvd (by decide) hd) hd hn))
  · exact root_order_six z h2 h3 h
  · have h12 := cyclo_annihilates Kind.six _ z h
    have hd : orderOf z ∣ 12 := orderOf_dvd_of_pow_eq_one h12
    have hs : orderOf (z^2) = 6 := by
      apply root_order_six _ h2 h3
      change z^4-z^2+1=0 at h
      linear_combination h
    have h6d : 6 ∣ orderOf z := hs ▸ orderOf_pow_dvd (x := z) 2
    have hcases : ∀ n ≤ 12, n ∣ 12 → 6 ∣ n → n = 6 ∨ n = 12 := by decide +kernel
    change orderOf z = 12
    rcases hcases _ (Nat.le_of_dvd (by decide) hd) hd h6d with he | he
    · have hp : z^6=1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [he])
      have hthree : (z^2)^3=1 := by rw [← pow_mul]; exact hp
      have hh := orderOf_dvd_of_pow_eq_one hthree
      rw [hs] at hh
      exact False.elim ((by decide : ¬ (6 : ℕ) ∣ 3) hh)
    · exact he

theorem numeral_ne_zero {r c : ℕ} (hc : 0 < c) (hlt : c < r) :
    (c : ZMod r) ≠ 0 := by
  intro hz
  have hd := (ZMod.natCast_eq_zero_iff c r).mp hz
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hc hd)

/-- A fresh divisor has the full order d*l, rather than the old order d. -/
theorem fresh_order (k : Kind) (t T l r : ℕ) (hl : l.Prime) (hr : r.Prime)
    (he : X k T = X k t ^ l) (hdiv : r ∣ A k T * B k T)
    (hfresh : ¬ r ∣ X k t ^ d k - 1) :
    orderOf (X k t : ZMod r) = d k*l ∧ 3 < r := by
  let _ : Fact r.Prime := ⟨hr⟩
  let z : ZMod r := X k t
  have hx : 1 ≤ X k t := (by decide : 1 ≤ 2).trans (base_ge_two k t)
  have hC : C k (z^l) = 0 := by
    have h := split_identity k T (ZMod r)
    have h0 : (A k T : ZMod r)*(B k T : ZMod r)=0 := by
      rw [← Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hdiv]
    rw [h0, he, Nat.cast_pow] at h
    exact h.symm
  have hpow := cyclo_annihilates k _ (z^l) hC
  have hzd : z ^ (l*d k) = 1 := by rwa [pow_mul]
  have hz : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.mul_ne_zero hl.ne_zero (degree_pos k).ne')] at hzd
    exact zero_ne_one hzd
  have hrgt : 3 < r := by
    by_contra! hle
    have hr2 := hr.two_le
    have hcases : r = 2 ∨ r = 3 := by omega
    have hd : r-1 ∣ d k := by
      rcases hcases with h | h
      · rw [h]; cases k <;> decide
      · rw [h]; cases k <;> decide
    have hh := dvd_trans (ZMod.orderOf_dvd_card_sub_one hz) hd
    exact hfresh ((predecessor_one_iff r _ _ hx).mpr (orderOf_dvd_iff_pow_eq_one.mp hh))
  have h2 : (2 : ZMod r) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using numeral_ne_zero (r:=r) (by decide : 0 < (2:ℕ)) (by omega : 2 < r)
  have h3 : (3 : ZMod r) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using numeral_ne_zero (r:=r) (by decide : 0 < (3:ℕ)) hrgt
  have horder := root_exact_order k (z^l) h2 h3 hC
  have hdd : d k ∣ orderOf z := horder ▸ orderOf_pow_dvd (x := z) l
  have hdl : orderOf z ∣ d k*l := by
    rw [mul_comm]
    exact orderOf_dvd_of_pow_eq_one hzd
  obtain ⟨u,hu⟩ := hdd
  rw [hu] at hdl
  have hul := (Nat.mul_dvd_mul_iff_left (degree_pos k)).mp hdl
  rcases hl.eq_one_or_self_of_dvd u hul with he1 | hel
  · have hzord : orderOf z = d k := by rw [hu,he1,mul_one]
    exact False.elim (hfresh ((predecessor_one_iff r _ _ hx).mpr
      (hzord ▸ pow_orderOf_eq_one z)))
  · exact ⟨by change orderOf z = _; rw [hu,hel],hrgt⟩

/-- No prime >3 can divide both factors of one split. -/
theorem distinct_factors (k : Kind) (T r : ℕ) (hr : r.Prime) (hrgt : 3 < r)
    (ha : r ∣ A k T) (hb : r ∣ B k T) : False := by
  let _ : Fact r.Prime := ⟨hr⟩
  have h2 : (2 : ZMod r) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using numeral_ne_zero (r:=r) (by decide : 0 < (2:ℕ)) (by omega : 2 < r)
  have h3 : (3 : ZMod r) ≠ 0 := by
    simpa only [Nat.cast_ofNat] using numeral_ne_zero (r:=r) (by decide : 0 < (3:ℕ)) hrgt
  have ha0 := (ZMod.natCast_eq_zero_iff _ _).mpr ha
  have hb0 := (ZMod.natCast_eq_zero_iff _ _).mpr hb
  have hC := split_identity k T (ZMod r)
  rw [ha0,hb0,zero_mul] at hC
  have hC := hC.symm
  let s : ZMod r := (T : ZMod r)+1
  have hs : s ≠ 0 := by
    intro h
    have hX : (X k T : ZMod r) = 0 := by
      simp only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      change (D k : ZMod r)*s^2=0
      rw [h, zero_pow (by decide),mul_zero]
    rw [hX] at hC
    cases k <;> simp [C] at hC
  have h4 : (4 : ZMod r) ≠ 0 := by
    rw [show (4 : ZMod r) = 2*2 by ring]
    exact mul_ne_zero h2 h2
  cases k
  · have h : (4 : ZMod r)*s=0 := by
      dsimp [s]
      simp only [A,B,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at ha0 hb0
      linear_combination hb0-ha0
    exact (mul_ne_zero h4 hs) h
  · have h : (2 : ZMod r)*3*s=0 := by
      dsimp [s]
      simp only [A,B,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at ha0 hb0
      linear_combination hb0-ha0
    exact (mul_ne_zero (mul_ne_zero h2 h3) hs) h
  · have h : (4 : ZMod r)*3*s*(6*s^2+1)=0 := by
      dsimp [s]
      simp only [A,B,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at ha0 hb0
      linear_combination hb0-ha0
    have hn : (6 : ZMod r)*s^2+1 ≠ 0 := by
      intro he
      have hX : (X Kind.six T : ZMod r) = -1 := by
        simp only [X,D,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
        change (6 : ZMod r)*s^2 = -1
        linear_combination he
      rw [hX] at hC
      norm_num [C] at hC
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero h4 h3) hs) hn) h

theorem equal_order_excludes (x p r : ℕ) (hx : 2 ≤ x) (hr : r.Prime) (hpr : p < r)
    (hord : orderOf (x : ZMod p) = orderOf (x : ZMod r))
    (b : ℕ) (hb : 0 < b) : (x^b-1).maxPrimeFac ≠ p := by
  intro he
  have hd : p ∣ x^b-1 := he ▸ Nat.maxPrimeFac_dvd
  have hp := (predecessor_one_iff p x b (by omega)).mp hd
  have h := orderOf_dvd_of_pow_eq_one hp
  rw [hord] at h
  have hrd := (predecessor_one_iff r x b (by omega)).mpr (orderOf_dvd_iff_pow_eq_one.mp h)
  have hxb : x ≤ x^b := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < x) (by omega : 1 ≤ b)
  have hmax := Nat.le_maxPrimeFac (by omega : x^b-1 ≠ 0) hr hrd
  rw [he] at hmax
  omega

/-- Every square-class base 2s², 3s² or 6s² has infinitely many absent primes. -/
theorem infinite_missing_for_kind (k : Kind) (t : ℕ) :
    {p : ℕ | p.Prime ∧ ∀ b : ℕ, 0 < b → (X k t ^ b - 1).maxPrimeFac ≠ p}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro H
  let x := X k t
  let R := x^d k-1
  let M := R^2
  let c := M.totient
  have hx : 2 ≤ x := base_ge_two k t
  have hd := degree_pos k
  have hxd : x ≤ x^d k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < x) hd
  have hRpos : 0 < R := by dsimp [R]; omega
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hc : 0 < c := Nat.totient_pos.mpr hMpos
  have hcopR : x.Coprime R := by
    apply Nat.coprime_of_dvd'
    intro p hp hpx hpR
    have hpow : p ∣ x^d k := dvd_pow hpx hd.ne'
    have h := Nat.dvd_sub hpow hpR
    have he : x^d k-R=1 := by dsimp [R]; omega
    rwa [he] at h
  have hcopM : x.Coprime M := hcopR.pow_right 2
  let _ : NeZero M := ⟨hMpos.ne'⟩
  have hc2 : 0 < 2*c := by omega
  obtain ⟨l,hl,hlgt,hmod⟩ := Nat.exists_prime_gt_modEq_one (k := 2*c) (max H 3) hc2.ne'
  have hlg : 3 < l := (le_max_right _ _).trans_lt hlgt
  obtain ⟨j,hj⟩ := hmod.symm.dvd'
  have hle : l = 2*(c*j)+1 := by rw [Nat.mul_assoc] at hj; omega
  have hjpos : 0 < c*j := by omega
  let s := (t+1)*x^(c*j)
  let T := s-1
  have hxj : x ≤ x^(c*j) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < x) hjpos
  have hs : t+1 < s := by
    have h := Nat.mul_lt_mul_of_pos_left (show 1 < x^(c*j) by omega) (by omega : 0 < t+1)
    simpa only [mul_one,s] using h
  have hT : t < T := by dsimp [T]; omega
  have hTs : T+1=s := by dsimp [T]; omega
  have hpow : (x : ZMod M)^c=1 := by
    have h := (ZMod.natCast_eq_natCast_iff _ _ M).mpr (Nat.ModEq.pow_totient hcopM)
    simpa only [Nat.cast_pow,Nat.cast_one,c] using h
  have hpj : (x : ZMod M)^(c*j)=1 := by rw [pow_mul,hpow,one_pow]
  have hS : (s : ZMod M) = (t : ZMod M)+1 := by
    simp only [s,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,hpj,mul_one]
  have hTm : (T : ZMod M) = (t : ZMod M) := by
    change ((s-1 : ℕ) : ZMod M) = _
    rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one,hS,add_sub_cancel_right]
  have ham : A k t ≡ A k T [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    cases k <;> simp only [A,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,hTm]
  have hbm : B k t ≡ B k T [MOD M] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ M).mp
    cases k <;> simp only [B,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hTm]
  have he : X k T = X k t ^ l := by
    calc
      X k T = x*(x^(c*j))^2 := by
        simp only [X,hTs,s,mul_pow,x]
        ring
      _ = x^l := by rw [← pow_mul,← pow_succ']; congr 1; omega
  obtain ⟨had,hbd⟩ := old_factors_divide k t
  obtain ⟨hag,hbg⟩ := factors_grow k hT
  obtain ⟨p,hp,hpa,hpR⟩ := fresh_factor (R:=R) had hag ham
  obtain ⟨r,hr,hrb,hrR⟩ := fresh_factor (R:=R) hbd hbg hbm
  obtain ⟨hpo,hp3⟩ := fresh_order k t T l p hl hp he (dvd_mul_of_dvd_left hpa _) hpR
  obtain ⟨hro,hr3⟩ := fresh_order k t T l r hl hr he (dvd_mul_of_dvd_right hrb _) hrR
  have hne : p ≠ r := by
    intro h
    subst r
    exact distinct_factors k T p hp hp3 hpa hrb
  have hpbound : d k*l ≤ p := by
    let _ : NeZero p := ⟨hp.ne_zero⟩
    have h := orderOf_le_card_univ (x := (X k t : ZMod p))
    rw [ZMod.card p, hpo] at h
    exact h
  have hrbound : d k*l ≤ r := by
    let _ : NeZero r := ⟨hr.ne_zero⟩
    have h := orderOf_le_card_univ (x := (X k t : ZMod r))
    rw [ZMod.card r, hro] at h
    exact h
  have hlH : H < l := (le_max_left _ _).trans_lt hlgt
  have hlprod : l ≤ d k*l := Nat.le_mul_of_pos_left l hd
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨p,⟨hp,fun b hb => equal_order_excludes (X k t) p r hx hr h (hpo.trans hro.symm) b hb⟩,by omega⟩
  · exact ⟨r,⟨hr,fun b hb => equal_order_excludes (X k t) r p hx hp h (hro.trans hpo.symm) b hb⟩,by omega⟩

/-- Every primitive exponent ray (including all mixed primitive directions). -/
theorem all_primitive_rays (u v : ℕ) (hc : Nat.Coprime u v) :
    {p : ℕ | p.Prime ∧ ∀ b : ℕ, 0 < b →
      ((2^u*3^v)^b-1).maxPrimeFac ≠ p}.Infinite := by
  let a := u/2
  let b := v/2
  let s := 2^a*3^b
  let t := s-1
  have hs : 0 < s := by dsimp [s]; positivity
  have ht : t+1=s := by dsimp [t]; omega
  have hu := Nat.mod_add_div u 2
  have hv := Nat.mod_add_div v 2
  have hu2 : u%2=0 ∨ u%2=1 := by omega
  have hv2 : v%2=0 ∨ v%2=1 := by omega
  rcases hu2 with hu0 | hu1
  · rcases hv2 with hv0 | hv1
    · have hdu : 2 ∣ u := Nat.dvd_of_mod_eq_zero hu0
      have hdv : 2 ∣ v := Nat.dvd_of_mod_eq_zero hv0
      have h := Nat.dvd_gcd hdu hdv
      change u.gcd v=1 at hc
      rw [hc] at h
      exact False.elim ((by decide : ¬ (2:ℕ) ∣ 1) h)
    · have huE : u=2*a := by dsimp [a]; omega
      have hvE : v=2*b+1 := by dsimp [b]; omega
      have he : X Kind.three t=2^u*3^v := by
        rw [huE,hvE]
        simp only [X,D,ht,s,pow_add,pow_one,mul_pow,← pow_mul]
        rw [Nat.mul_comm 2 a, Nat.mul_comm 2 b]
        ring
      simpa only [he] using infinite_missing_for_kind Kind.three t
  · rcases hv2 with hv0 | hv1
    · have huE : u=2*a+1 := by dsimp [a]; omega
      have hvE : v=2*b := by dsimp [b]; omega
      have he : X Kind.two t=2^u*3^v := by
        rw [huE,hvE]
        simp only [X,D,ht,s,pow_add,pow_one,mul_pow,← pow_mul]
        rw [Nat.mul_comm 2 a, Nat.mul_comm 2 b]
        ring
      simpa only [he] using infinite_missing_for_kind Kind.two t
    · have huE : u=2*a+1 := by dsimp [a]; omega
      have hvE : v=2*b+1 := by dsimp [b]; omega
      have he : X Kind.six t=2^u*3^v := by
        rw [huE,hvE]
        simp only [X,D,ht,s,pow_add,pow_one,mul_pow,← pow_mul]
        rw [Nat.mul_comm 2 a, Nat.mul_comm 2 b]
        ring
      simpa only [he] using infinite_missing_for_kind Kind.six t

#print axioms split_identity
#print axioms fresh_factor
#print axioms cyclo_annihilates
#print axioms root_exact_order
#print axioms fresh_order
#print axioms distinct_factors
#print axioms equal_order_excludes
#print axioms infinite_missing_for_kind
#print axioms all_primitive_rays

end Erdos649AllRays
