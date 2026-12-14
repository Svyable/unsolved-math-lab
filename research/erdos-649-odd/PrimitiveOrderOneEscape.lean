/-
A primitive-ray obstruction to finite blocker strategies.
The minimal order-one sector itself admits infinitely many escape targets.
Imports the independently certified signed-lattice transfer from PR 195.
-/
import SignedLatticeEscape

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos649PrimitiveEscape
open Erdos649Signed

/-- Infinitely many target primes arise already from signed seeds 3^v-2. -/
theorem infinite_primitive_seeds :
    {p : ℕ | p.Prime ∧ 3 < p ∧ ∃ v : ℕ, 0 < v ∧
      (3^v-2 : ℕ).maxPrimeFac = p}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro C
  let H := max C 3
  let v := H.factorial
  have hH3 : 3 ≤ H := le_max_right _ _
  have hv : 0 < v := Nat.factorial_pos H
  have h2d : 2 ∣ v := Nat.dvd_factorial (by decide) (by omega)
  have hv2 := Nat.le_of_dvd hv h2d
  have hpow9 : 9 ≤ (3 : ℕ)^v :=
    Nat.pow_le_pow_right (by decide : 0 < 3) hv2
  let p := (3^v-2 : ℕ).maxPrimeFac
  have hp : p.Prime := Nat.prime_maxPrimeFac_of_one_lt _ (by omega)
  have hpd : p ∣ 3^v-2 := Nat.maxPrimeFac_dvd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
  rw [Nat.cast_sub (by omega : 2 ≤ (3:ℕ)^v), Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_ofNat, sub_eq_zero] at hz
  have hp3 : p ≠ 3 := by
    intro he
    have hpd3 : 3 ∣ 3^v-2 := he ▸ hpd
    have hz' : (3 : ZMod 3)^v = 2 := by
      have h := (ZMod.natCast_eq_zero_iff _ _).mpr hpd3
      rw [Nat.cast_sub (by omega : 2 ≤ (3 : ℕ)^v), Nat.cast_pow,
        Nat.cast_ofNat, Nat.cast_ofNat, sub_eq_zero] at h
      exact h
    rw [show (3 : ZMod 3)=0 by decide, zero_pow hv.ne'] at hz'
    exact (by decide : (0 : ZMod 3) ≠ 2) hz'
  have hpH : H < p := by
    by_contra! hle
    let _ : Fact p.Prime := ⟨hp⟩
    have hnz : (3 : ZMod p) ≠ 0 := by
      intro he
      have hd := (ZMod.natCast_eq_zero_iff 3 p).mp (by
        simpa only [Nat.cast_ofNat] using he)
      exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)
    have hf := ZMod.pow_card_sub_one_eq_one hnz
    obtain ⟨k,hk⟩ := Nat.dvd_factorial (by have := hp.two_le; omega : 0 < p-1)
      (by omega : p-1 ≤ H)
    have hpow : (3 : ZMod p)^v = 1 := by
      dsimp [v]
      rw [hk,pow_mul,hf,one_pow]
    have h12 : (1 : ZMod p) = 2 := hpow.symm.trans hz
    have h0 : (1 : ZMod p) = 0 := by linear_combination -h12
    exact one_ne_zero h0
  have hHC : C ≤ H := le_max_left _ _
  exact ⟨p,⟨hp,by omega,v,hv,rfl⟩,by omega⟩

/-- Lifting u=1 preserves coprimality of the two exponents, so the
constructed endpoint is already on its primitive ray with order one. -/
theorem primitive_seed_escape (p v H : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (hv : 0 < v) (hmax : (3^v-2 : ℕ).maxPrimeFac = p) (hpH : p ≤ H) :
    ∃ a : ℕ, 0 < a ∧ Nat.Coprime a v ∧
      orderOf ((2^a*3^v : ℕ) : ZMod p) = 1 ∧
      (2^a*3^v : ℕ).maxPrimeFac = 3 ∧ p ∣ 2^a*3^v-1 ∧
      ∀ r : ℕ, r.Prime → p < r → r ≤ H → ¬ r ∣ 2^a*3^v-1 := by
  let K := max H v
  let a := liftExp 1 K
  have hHK : H ≤ K := le_max_left _ _
  have hvK : v ≤ K := le_max_right _ _
  have hpK : p ≤ K := hpH.trans hHK
  have hK : 3 < K := by omega
  have ha : 0 < a := lift_exp_positive 1 K (by decide) hK
  have haeq : a = K.factorial-1 := by simp [a,liftExp]
  have hvF : v ∣ K.factorial := Nat.dvd_factorial hv hvK
  have hcop : Nat.Coprime a v := by
    change a.gcd v=1
    apply Nat.gcd_eq_one_iff.mpr
    intro r hra hrv
    have hrF := dvd_trans hrv hvF
    have h := Nat.dvd_sub hrF hra
    have hdiff : K.factorial-a=1 := by have := Nat.factorial_pos K; omega
    rw [hdiff] at h
    exact Nat.dvd_one.mp h
  have h3 : 3 ≤ (3 : ℕ)^v := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 3) hv
  have hgap : (2:ℕ)^1 ≤ 3^v := by rw [pow_one]; omega
  have hpold : p ∣ 3^v-2^1 := by
    simpa only [pow_one] using (hmax ▸ Nat.maxPrimeFac_dvd : p ∣ 3^v-2)
  have hpd : p ∣ 2^a*3^v-1 :=
    (signed_window_iff 1 v K p hp hp3 hpK hgap).mpr hpold
  have hpos : 1 ≤ (2:ℕ)^a*3^v :=
    Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide)))
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
  rw [Nat.cast_sub hpos, Nat.cast_one, sub_eq_zero] at hz
  have he : orderOf ((2^a*3^v : ℕ) : ZMod p)=1 := orderOf_eq_one_iff.mpr hz
  refine ⟨a,ha,hcop,he,mixed_max_three a v ha hv,hpd,?_⟩
  intro r hr hpr hrH hdiv
  have hrd := (signed_window_iff 1 v K r hr (by omega) (hrH.trans hHK) hgap).mp hdiv
  have hrle := Nat.le_maxPrimeFac (by omega : 3^v-2 ≠ 0) hr
    (by simpa only [pow_one] using hrd)
  rw [hmax] at hrle
  omega

/-- Infinitely many targets evade every finite larger-prime cover even
when restricted to primitive positive rays and their minimal return e=1. -/
theorem infinite_order_one_escape :
    {p : ℕ | p.Prime ∧ 3 < p ∧ ∀ H : ℕ, p ≤ H →
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
        orderOf ((2^a*3^b : ℕ) : ZMod p) = 1 ∧
        (2^a*3^b : ℕ).maxPrimeFac = 3 ∧ p ∣ 2^a*3^b-1 ∧
        ∀ r : ℕ, r.Prime → p < r → r ≤ H → ¬ r ∣ 2^a*3^b-1}.Infinite := by
  apply infinite_primitive_seeds.mono
  intro p hp
  obtain ⟨v,hv,hmax⟩ := hp.2.2
  refine ⟨hp.1,hp.2.1,?_⟩
  intro H hpH
  obtain ⟨a,ha,hcop,he,hm,hpd,havoid⟩ :=
    primitive_seed_escape p v H hp.1 hp.2.1 hv hmax hpH
  exact ⟨a,v,ha,hv,hcop,he,hm,hpd,havoid⟩

theorem primitive_escape_79 (H : ℕ) (hH : 79 ≤ H) :
    ∃ a : ℕ, 0 < a ∧ Nat.Coprime a 4 ∧
      orderOf ((2^a*3^4 : ℕ) : ZMod 79) = 1 ∧
      (2^a*3^4 : ℕ).maxPrimeFac = 3 ∧ 79 ∣ 2^a*3^4-1 ∧
      ∀ r : ℕ, r.Prime → 79 < r → r ≤ H → ¬ r ∣ 2^a*3^4-1 :=
  primitive_seed_escape 79 4 H (by decide) (by decide) (by decide) (by decide +kernel) hH

#print axioms infinite_primitive_seeds
#print axioms primitive_seed_escape
#print axioms infinite_order_one_escape
#print axioms primitive_escape_79
end Erdos649PrimitiveEscape
