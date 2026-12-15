/-
Pell-rank valuation budget for a smooth consecutive pair.
This is an independent alternative to the Lehmer cutoff: it uses the
already certified normalized Pell congruence, not primitive divisors.
-/
import FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac
import Mathlib.NumberTheory.PellMatiyasevic
import Mathlib.NumberTheory.Pell
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Erdos649PellBudget

variable {a : ℕ} (ha : 1 < a)

abbrev U (n : ℕ) : ℕ := Pell.yn ha n
abbrev V (n : ℕ) : ℕ := Pell.xn ha n

theorem U_pos (n : ℕ) (hn : 0 < n) : 0 < U ha n :=
  hn.trans_le (Pell.yn_ge_n ha n)

theorem no_common_prime (r m : ℕ) (hr : r.Prime) (h : r ∣ U ha m) :
    ¬ r ∣ V ha m := by
  intro hv
  have hd := Nat.dvd_gcd hv h
  have hc : (V ha m).gcd (U ha m) = 1 := Pell.xy_coprime ha m
  rw [hc] at hd
  exact hr.not_dvd_one hd

/-- The exact congruence of the integer quotient of two Pell terms. -/
theorem quotient_congruence (m k : ℕ) (hm : 0 < m) :
    ∃ c : ℕ, U ha (m*k) = U ha m*c ∧
      c ≡ k * V ha m^(k-1) [MOD (U ha m)^2] := by
  obtain ⟨c,hc⟩ := Pell.y_mul_dvd ha m k
  refine ⟨c,hc,?_⟩
  have h := (Pell.xy_modEq_yn ha m k).2
  change U ha (m*k) ≡ k * V ha m^(k-1) * U ha m [MOD (U ha m)^3] at h
  change U ha (m*k) = U ha m*c at hc
  rw [hc] at h
  apply Nat.ModEq.mul_left_cancel' (U_pos ha m hm).ne'
  convert h using 1 <;> ring

/-- Valuations are determined by a congruence one power above the
valuation of the reference integer. -/
theorem valuation_congruent (r M x y : ℕ) (hr : r.Prime)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≡ y [MOD M])
    (hM : r^(y.factorization r+1) ∣ M) :
    x.factorization r = y.factorization r := by
  have hlo : r^(y.factorization r) ∣ M :=
    (pow_dvd_pow r (Nat.le_succ _)).trans hM
  have hyd : r^(y.factorization r) ∣ y :=
    (hr.pow_dvd_iff_le_factorization hy).mpr le_rfl
  have hxd := (h.dvd_iff hlo).mpr hyd
  have hle := (hr.pow_dvd_iff_le_factorization hx).mp hxd
  have hnot : ¬ r^(y.factorization r+1) ∣ y := by
    intro hh
    have := (hr.pow_dvd_iff_le_factorization hy).mp hh
    omega
  have hn : ¬ r^(y.factorization r+1) ∣ x := fun hx' =>
    hnot ((h.dvd_iff hM).mp hx')
  by_contra he
  have hg : y.factorization r+1 ≤ x.factorization r := by omega
  exact hn ((hr.pow_dvd_iff_le_factorization hx).mpr hg)

/-- The one-step lifting identity, including the prime two. The small
index-valuation hypothesis is sufficient because the modulus is U_m². -/
theorem valuation_small_multiplier (r m k : ℕ) (hr : r.Prime)
    (hm : 0 < m) (hk : 0 < k) (hmr : r ∣ U ha m)
    (hsmall : k.factorization r ≤ 1) :
    (U ha (m*k)).factorization r =
      (U ha m).factorization r + k.factorization r := by
  obtain ⟨c,hc,hmod⟩ := quotient_congruence ha m k hm
  have hmn := (U_pos ha m hm).ne'
  have hmk := (U_pos ha (m*k) (Nat.mul_pos hm hk)).ne'
  have hc0 : c ≠ 0 := by
    intro hz
    apply hmk
    rw [hc,hz,mul_zero]
  have hV : 0 < V ha m := Pell.x_pos ha m
  have hVpow : (V ha m^(k-1)) ≠ 0 := pow_ne_zero _ hV.ne'
  have hVnot : ¬ r ∣ V ha m^(k-1) := fun h =>
    no_common_prime ha r m hr hmr (hr.dvd_of_dvd_pow h)
  have hy0 : k * V ha m^(k-1) ≠ 0 := mul_ne_zero hk.ne' hVpow
  have hyv : (k * V ha m^(k-1)).factorization r = k.factorization r := by
    rw [Nat.factorization_mul hk.ne' hVpow,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hVnot,add_zero]
  have hM : r^((k * V ha m^(k-1)).factorization r+1) ∣ (U ha m)^2 := by
    rw [hyv]
    exact (pow_dvd_pow r (by omega : k.factorization r+1 ≤ 2)).trans
      (pow_dvd_pow_of_dvd hmr 2)
  have hcv := valuation_congruent r _ _ _ hr hc0 hy0 hmod hM
  rw [hyv] at hcv
  rw [hc,Nat.factorization_mul hmn hc0,Finsupp.add_apply,hcv]

/-- Full valuation growth on multiples of any positive index already
containing r; induction on the multiplier removes the small-index
restriction. This is the Pell LTE identity. -/
theorem valuation_on_multiple (r : ℕ) (hr : r.Prime) (m : ℕ)
    (hm : 0 < m) (hmr : r ∣ U ha m) (k : ℕ) (hk : 0 < k) :
    (U ha (m*k)).factorization r =
      (U ha m).factorization r + k.factorization r := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : r ∣ k
    · obtain ⟨j,hj⟩ := h
      have hjp : 0 < j := by
        by_contra! hz
        have hj0 : j = 0 := by omega
        rw [hj,hj0,mul_zero] at hk
        omega
      have hjk : j < k := by
        rw [hj]
        have := Nat.mul_lt_mul_of_pos_right hr.one_lt hjp
        simpa only [one_mul] using this
      have hmr' : r ∣ U ha (m*j) := hmr.trans (Pell.y_mul_dvd ha m j)
      have hs := valuation_small_multiplier ha r (m*j) r hr
        (Nat.mul_pos hm hjp) hr.pos hmr' (by rw [hr.factorization_self])
      have hi := ih j hjk hjp
      have he : m*k = (m*j)*r := by rw [hj]; ring
      rw [he,hs,hi,hr.factorization_self,hj,
        Nat.factorization_mul hr.ne_zero hjp.ne',Finsupp.add_apply,
        hr.factorization_self]
      omega
    · exact valuation_small_multiplier ha r m k hr hm hk hmr
        (by rw [Nat.factorization_eq_zero_of_not_dvd h]; decide)

/-- The first positive r-hit is a rank of apparition: every other hit is
at a multiple of it. No bound on the first rank is needed here. -/
theorem rank_dvd (r m n : ℕ) (hr : r.Prime) (hm : 0 < m)
    (hmr : r ∣ U ha m)
    (hmin : ∀ j : ℕ, 0 < j → j < m → ¬ r ∣ U ha j)
    (hnr : r ∣ U ha n) : m ∣ n := by
  let t := n % m
  let s := m * (n/m)
  have hn : t+s=n := Nat.mod_add_div n m
  have hsr : r ∣ U ha s := hmr.trans (Pell.y_mul_dvd ha m (n/m))
  have hsum : r ∣ V ha t * U ha s + U ha t * V ha s := by
    rw [← Pell.yn_add ha t s,hn]
    exact hnr
  have h1 : r ∣ V ha t * U ha s := dvd_mul_of_dvd_right hsr _
  have h2 : r ∣ U ha t * V ha s := (Nat.dvd_add_iff_right h1).mpr hsum
  have ht : r ∣ U ha t := (hr.dvd_mul.mp h2).resolve_right
    (no_common_prime ha r s hr hsr)
  have htm : t < m := Nat.mod_lt n hm
  have ht0 : t = 0 := by
    by_contra he
    exact hmin t (Nat.pos_of_ne_zero he) htm ht
  exact Nat.dvd_of_mod_eq_zero ht0

/-- A single supplied positive hit t yields a valuation budget on EVERY
positive term, with only the valuation of the index as extra cost. -/
theorem prime_budget (r n t : ℕ) (hr : r.Prime) (hn : 0 < n)
    (ht : 0 < t) (htr : r ∣ U ha t) :
    (U ha n).factorization r ≤ n.factorization r + (U ha t).factorization r := by
  by_cases hnr : r ∣ U ha n
  · let hex : ∃ m : ℕ, 0 < m ∧ r ∣ U ha m := ⟨t,ht,htr⟩
    let m := Nat.find hex
    have hspec := Nat.find_spec hex
    have hm : 0 < m := hspec.1
    have hmr : r ∣ U ha m := hspec.2
    have hmin : ∀ j : ℕ, 0 < j → j < m → ¬ r ∣ U ha j := by
      intro j hj hjm hjr
      exact Nat.find_min hex hjm ⟨hj,hjr⟩
    obtain ⟨k,hk⟩ := rank_dvd ha r m n hr hm hmr hmin hnr
    have hkp : 0 < k := by
      by_contra! h
      have hk0 : k=0 := by omega
      rw [hk,hk0,mul_zero] at hn
      omega
    have hmt := rank_dvd ha r m t hr hm hmr hmin htr
    have hmd : U ha m ∣ U ha t := (Pell.y_dvd_iff ha m t).mpr hmt
    have hfv := ((Nat.factorization_le_iff_dvd (U_pos ha m hm).ne'
      (U_pos ha t ht).ne').mpr hmd) r
    have hkn : k ∣ n := by rw [hk]; exact dvd_mul_left _ _
    have hkv := ((Nat.factorization_le_iff_dvd hkp.ne' hn.ne').mpr hkn) r
    have hl := valuation_on_multiple ha r hr m hm hmr k hkp
    have hval : (U ha n).factorization r = (U ha m).factorization r + k.factorization r := by
      rw [hk,hl]
    rw [hval]
    calc
      (U ha m).factorization r + k.factorization r ≤
          (U ha t).factorization r + n.factorization r := Nat.add_le_add hfv hkv
      _ = _ := add_comm _ _
  · rw [Nat.factorization_eq_zero_of_not_dvd hnr]
    exact Nat.zero_le _

/-- A finite prime-rank certificate gives an explicit effective bound
on all smooth terms, not just a selected scan range. -/
theorem smooth_index_dvd (B C n : ℕ) (hC : 0 < C) (hn : 0 < n)
    (hsm : (U ha n).maxPrimeFac ≤ B)
    (hcert : ∀ r : ℕ, r.Prime → r ≤ B →
      ∃ t : ℕ, 0 < t ∧ r ∣ U ha t ∧
        (U ha t).factorization r ≤ C.factorization r) :
    U ha n ∣ n*C := by
  apply (Nat.factorization_prime_le_iff_dvd (U_pos ha n hn).ne'
    (mul_ne_zero hn.ne' hC.ne')).mp
  intro r hr
  rw [Nat.factorization_mul hn.ne' hC.ne',Finsupp.add_apply]
  by_cases h : r ∣ U ha n
  · have hrB := (Nat.le_maxPrimeFac (U_pos ha n hn).ne' hr h).trans hsm
    obtain ⟨t,ht,htr,hval⟩ := hcert r hr hrB
    exact (prime_budget ha r n t hr hn ht htr).trans (Nat.add_le_add_left hval _)
  · rw [Nat.factorization_eq_zero_of_not_dvd h]
    exact Nat.zero_le _

theorem U_double (n : ℕ) : 2*U ha n ≤ U ha (n+1) := by
  change 2*Pell.yn ha n ≤ Pell.yn ha (n+1)
  rw [Pell.yn_succ]
  calc
    2*Pell.yn ha n = Pell.yn ha n*2 := mul_comm _ _
    _ ≤ Pell.yn ha n*a := Nat.mul_le_mul_left _ ha
    _ ≤ _ := Nat.le_add_left _ _

/-- Crossing the linear budget once gives a bound for every subsequent
index, by exponential growth. -/
theorem smooth_index_bound (B C K n : ℕ) (hC : 0 < C) (hn : 0 < n)
    (hsm : (U ha n).maxPrimeFac ≤ B)
    (hcert : ∀ r : ℕ, r.Prime → r ≤ B →
      ∃ t : ℕ, 0 < t ∧ r ∣ U ha t ∧
        (U ha t).factorization r ≤ C.factorization r)
    (hcut : (K+1)*C < U ha (K+1)) : n ≤ K := by
  have hdiv := smooth_index_dvd ha B C n hC hn hsm hcert
  have hle := Nat.le_of_dvd (Nat.mul_pos hn hC) hdiv
  have htail : ∀ j : ℕ, (K+1+j)*C < U ha (K+1+j) := by
    intro j
    induction j with
    | zero => simpa only [add_zero] using hcut
    | succ j ih =>
      have hh := Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 2)
      have hh' : (K+1+(j+1))*C ≤ 2*((K+1+j)*C) := by
        rw [← Nat.mul_assoc]
        apply Nat.mul_le_mul_right
        omega
      have hd := U_double ha (K+1+j)
      have he : K+1+(j+1)=K+1+j+1 := by omega
      rw [he]
      exact (hh'.trans_lt hh).trans_le hd
  by_contra! h
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show K+1 ≤ n by omega)
  have hh := htail j
  rw [← hj] at hh
  omega

#print axioms quotient_congruence
#print axioms valuation_congruent
#print axioms valuation_small_multiplier
#print axioms valuation_on_multiple
#print axioms rank_dvd
#print axioms prime_budget
#print axioms smooth_index_dvd
#print axioms U_double
#print axioms smooth_index_bound

end Erdos649PellBudget
