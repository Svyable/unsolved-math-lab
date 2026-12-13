import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.GroupWithZero

open Filter
open scoped Topology

namespace HardyRadial

/-- Two-step ratio of the fourth power of the spherical normalization. -/
noncomputable def step (x : ℝ) : ℝ := (x + 4) * (x + 1)^4 / (x * (x + 2)^4)

theorem step_pos {x : ℝ} (hx : 2 ≤ x) : 0 < step x := by
  unfold step
  positivity

theorem step_lt_one {x : ℝ} (hx : 2 ≤ x) : step x < 1 := by
  have hx' : 0 < x := by linarith
  have hden : 0 < x * (x + 2)^4 := by positivity
  apply (div_lt_one hden).2
  have ht : 0 ≤ x - 2 := by linarith
  nlinarith [sq_nonneg (x - 2), pow_nonneg ht 3]

theorem step_lt_step_add_one {x : ℝ} (hx : 2 ≤ x) : step x < step (x + 1) := by
  have hx' : 0 < x := by linarith
  have h1 : 0 < x * (x + 2)^4 := by positivity
  have h2 : 0 < (x + 1) * (x + 1 + 2)^4 := by positivity
  unfold step
  apply (div_lt_div_iff₀ h1 h2).2
  have ht : 0 ≤ x - 2 := by linarith
  nlinarith [sq_nonneg (x - 2), pow_nonneg ht 3, pow_nonneg ht 4,
    pow_nonneg ht 5, pow_nonneg ht 6, pow_nonneg ht 7]

/-- A positive sequence with the Hardy radial recurrence and limit one
    strictly decreases at every dimension at least two, across both parities. -/
theorem adjacent {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hstep : ∀ n : ℕ, 2 ≤ n → a (n + 2) = step n * a n)
    (hlim : Tendsto a atTop (𝓝 1)) {n : ℕ} (hn : 2 ≤ n) :
    a (n + 1) < a n := by
  let q : ℕ → ℝ := fun k => a k / a (k + 1)
  have hshift : Tendsto (fun k => a (k + 1)) atTop (𝓝 1) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hqlim : Tendsto q atTop (𝓝 1) := by
    have h := hlim.div hshift (by norm_num : (1 : ℝ) ≠ 0)
    change Tendsto q atTop (𝓝 ((1 : ℝ) / 1)) at h
    simpa using h
  have hdecr (k : ℕ) (hk : 2 ≤ k) : q (k + 2) < q k := by
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk1 : 2 ≤ k + 1 := by omega
    have hR := step_lt_step_add_one hkR
    have hpos : 0 < step (↑k + 1) := step_pos (by linarith)
    change a (k + 2) / a (k + 2 + 1) < a k / a (k + 1)
    rw [show k + 2 + 1 = k + 1 + 2 by omega, hstep k hk, hstep (k+1) hk1]
    push_cast
    apply (div_lt_div_iff₀ (mul_pos hpos (ha (k+1))) (ha (k+1))).2
    calc
      step (k : ℝ) * a k * a (k + 1)
          < step ((k : ℝ) + 1) * a k * a (k + 1) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hR (ha k)) (ha (k+1))
      _ = a k * (step ((k : ℝ) + 1) * a (k + 1)) := by ring
  by_contra! hbad
  have hq : q n ≤ 1 := (div_le_one (ha (n+1))).2 hbad
  have hb : q (n+2) < 1 := (hdecr n hn).trans_le hq
  have hbound (j : ℕ) : q (n+2+2*j) ≤ q (n+2) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show n+2+2*(j+1) = n+2+2*j+2 by omega]
      exact (hdecr _ (by omega)).le.trans ih
  have hev : ∀ᶠ k in atTop, q (n+2) < q k := hqlim.eventually (lt_mem_nhds hb)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  exact (not_lt_of_ge (hbound N)) (hN _ (by omega))

local notation "Γ" => Real.Gamma

theorem gamma_mid_sq {x : ℝ} (hx : 0 < x) :
    Γ (x + 1 / 2)^2 ≤ Γ x * Γ (x + 1) := by
  have hx1 : 0 < x + 1 := by positivity
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hx hx1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
  rw [show (1 : ℝ)/2*x + 1/2*(x+1) = x+1/2 by ring, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow] at h
  have hp : 0 ≤ Γ (x+1/2) := (Real.Gamma_pos_of_pos (by positivity)).le
  calc
    Γ (x+1/2)^2 ≤ (Real.sqrt (Γ x) * Real.sqrt (Γ (x+1)))^2 :=
      pow_le_pow_left₀ hp h _
    _ = Γ x * Γ (x+1) := by
      rw [mul_pow, Real.sq_sqrt (Real.Gamma_pos_of_pos hx).le,
        Real.sq_sqrt (Real.Gamma_pos_of_pos hx1).le]

/-- Square of the normalized mean of a chi-distributed radius at dimension 2x. -/
noncomputable def meanSq (x : ℝ) : ℝ := (Γ (x+1/2) / Γ x)^2 / x

theorem meanSq_bounds {x : ℝ} (hx : 0 < x) :
    x / (x+1/2) ≤ meanSq x ∧ meanSq x ≤ 1 := by
  have hxp : 0 < x + 1/2 := by positivity
  have hg : 0 < Γ x := Real.Gamma_pos_of_pos hx
  have hgh : 0 < Γ (x + 1/2) := Real.Gamma_pos_of_pos hxp
  have h := gamma_mid_sq hx
  rw [Real.Gamma_add_one hx.ne'] at h
  have h' := gamma_mid_sq hxp
  rw [show x+1/2+1/2 = x+1 by ring, Real.Gamma_add_one hx.ne',
    Real.Gamma_add_one hxp.ne'] at h'
  unfold meanSq
  rw [div_pow, div_div]
  constructor
  · apply (div_le_div_iff₀ hxp (mul_pos (sq_pos_of_pos hg) hx)).2
    nlinarith
  · apply (div_le_one (mul_pos (sq_pos_of_pos hg) hx)).2
    nlinarith

/-- Fourth power of the Hardy spherical normalization factor, for integers n ≥ 1. -/
noncomputable def gammaFactor (n : ℕ) : ℝ :=
  if n = 0 then 1 else 4 * ((n : ℝ)+2) / (n : ℝ)^3 * (Γ (((n : ℝ)+1)/2) / Γ ((n : ℝ)/2))^4

theorem gammaFactor_pos (n : ℕ) : 0 < gammaFactor n := by
  unfold gammaFactor
  split
  · norm_num
  · have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by assumption)
    have g₁ := Real.Gamma_pos_of_pos (s := ((n : ℝ)+1)/2) (by positivity)
    have g₂ := Real.Gamma_pos_of_pos (s := (n : ℝ)/2) (by positivity)
    positivity

theorem gammaFactor_step (n : ℕ) (hn : 2 ≤ n) :
    gammaFactor (n + 2) = step n * gammaFactor n := by
  have hn0 : n ≠ 0 := by omega
  have hn2 : n+2 ≠ 0 := by omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have h1 : 0 < ((n : ℝ) + 1) / 2 := by positivity
  have h2 : 0 < (n : ℝ) / 2 := by positivity
  have hg : 0 < Γ ((n : ℝ)/2) := Real.Gamma_pos_of_pos h2
  simp only [gammaFactor, if_neg hn0, if_neg hn2, step, Nat.cast_add, Nat.cast_ofNat]
  rw [show ((n : ℝ)+2+1)/2 = ((n : ℝ)+1)/2+1 by ring,
    show ((n : ℝ)+2)/2 = (n : ℝ)/2+1 by ring,
    Real.Gamma_add_one h1.ne', Real.Gamma_add_one h2.ne']
  field_simp
  ring

theorem gammaFactor_as_meanSq (n : ℕ) (hn : n ≠ 0) :
    gammaFactor n = (1 + 2/(n : ℝ)) * meanSq ((n : ℝ)/2)^2 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hg : 0 < Γ ((n : ℝ)/2) := Real.Gamma_pos_of_pos (by positivity)
  simp only [gammaFactor, if_neg hn, meanSq]
  rw [show ((n : ℝ)+1)/2 = (n : ℝ)/2+1/2 by ring]
  field_simp
  ring

theorem meanSq_tendsto : Tendsto (fun n : ℕ => meanSq ((n : ℝ)/2)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ 
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := meanSq_bounds (x := (n : ℝ)/2) (by positivity)
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h.2)]
  have hk : 0 < (n : ℝ)/2+1/2 := by positivity
  have h' := (div_le_iff₀ hk).1 h.1
  apply (le_div_iff₀ hnR).2
  have h'' : 0 ≤ (1 - meanSq ((n : ℝ)/2)) := sub_nonneg.mpr h.2
  nlinarith

theorem gammaFactor_tendsto : Tendsto gammaFactor atTop (𝓝 1) := by
  have hCoeff : Tendsto (fun n : ℕ => 1+2/(n : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  have h := hCoeff.mul (meanSq_tendsto.pow 2)
  have he : gammaFactor =ᶠ[atTop] fun n : ℕ => (1+2/(n : ℝ)) * meanSq ((n : ℝ)/2)^2 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact gammaFactor_as_meanSq n (by omega)
  have hf := h.congr' he.symm
  simpa using hf

theorem gammaFactor_adjacent {n : ℕ} (hn : 2 ≤ n) :
    gammaFactor (n+1) < gammaFactor n :=
  adjacent gammaFactor_pos gammaFactor_step gammaFactor_tendsto hn

theorem gammaFactor_strictAnti : StrictAntiOn gammaFactor (Set.Ici 2) := by
  apply strictAntiOn_of_succ_lt Set.ordConnected_Ici
  intro n _ hn _
  exact gammaFactor_adjacent hn

theorem gammaFactor_two : gammaFactor 2 = Real.pi^2 / 8 := by
  have hhalf : Γ (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3:ℝ)/2=1/2+1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hs := Real.sq_sqrt Real.pi_pos.le
  norm_num [gammaFactor, Real.Gamma_one, hhalf]
  nlinarith [congrArg (fun x : ℝ => x^2) hs]

theorem gammaFactor_three : gammaFactor 3 = 320 / (27 * Real.pi^2) := by
  have hhalf : Γ (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3:ℝ)/2=1/2+1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos_of_pos Real.pi_pos
  have hs := Real.sq_sqrt Real.pi_pos.le
  norm_num [gammaFactor, Real.Gamma_two, hhalf]
  field_simp
  nlinarith [congrArg (fun x : ℝ => x^2) hs]

#print axioms gammaFactor_tendsto
#print axioms gammaFactor_step
#print axioms gammaFactor_strictAnti
#print axioms gammaFactor_two
#print axioms gammaFactor_three

end HardyRadial
