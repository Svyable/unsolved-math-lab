import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Order.LiminfLimsup

open Filter Real
open scoped Topology

namespace RamseyBracket

/-- Root bound from an eventual exponential upper bound. -/
theorem root_le_of_le_exp_mul_pow {R : ℕ → ℝ} {δ : ℝ} {k : ℕ} (hk : k ≠ 0)
    (hR : 0 ≤ R k) (h : R k ≤ Real.exp (-δ * k) * 4 ^ k) :
    R k ^ (1 / (k : ℝ)) ≤ 4 * Real.exp (-δ) := by
  have hbase : (0:ℝ) ≤ 4 * Real.exp (-δ) := by positivity
  have hexp : Real.exp (-δ * k) = Real.exp (-δ) ^ k := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have heq : Real.exp (-δ * k) * 4 ^ k = (4 * Real.exp (-δ)) ^ k := by
    rw [hexp, mul_pow, mul_comm]
  calc R k ^ (1 / (k : ℝ))
      ≤ (Real.exp (-δ * k) * 4 ^ k) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow hR h (by positivity)
    _ = 4 * Real.exp (-δ) := by
        rw [heq, one_div, Real.pow_rpow_inv_natCast hbase hk]

/-- Extraction: eventual `R k ≤ exp (-δk) * 4^k` (the shape of
PALOMAR-2026-12-11-000041, two-colour case) gives `limsup R k ^ (1/k) ≤ 4 e^{-δ}`. -/
theorem limsup_root_le {R : ℕ → ℝ} (hR : ∀ k, 0 ≤ R k) {δ : ℝ}
    (h : ∀ᶠ k in atTop, R k ≤ Real.exp (-δ * k) * 4 ^ k) :
    limsup (fun k => R k ^ (1 / (k : ℝ))) atTop ≤ 4 * Real.exp (-δ) := by
  apply Filter.limsup_le_of_le
  · exact Filter.IsCoboundedUnder.of_frequently_ge (a := 0)
      (Filter.Eventually.frequently (Eventually.of_forall fun k => Real.rpow_nonneg (hR k) _))
  · filter_upwards [h, eventually_ne_atTop 0] with k hk hk0
    exact root_le_of_le_exp_mul_pow hk0 (hR k) hk

/-- Root bound from an eventual `c * (√2)^k ≤ R k` lower bound, `c > 0`:
the root is at least `c^(1/k) * √2`. -/
theorem root_ge_of_ge_mul_pow {R : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : k ≠ 0)
    (h : c * Real.sqrt 2 ^ k ≤ R k) :
    c ^ (1 / (k : ℝ)) * Real.sqrt 2 ≤ R k ^ (1 / (k : ℝ)) := by
  have hsqrt : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hck : (c ^ (1 / (k : ℝ))) ^ k = c := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow hc.le hk
  have heq : c * Real.sqrt 2 ^ k = (c ^ (1 / (k : ℝ)) * Real.sqrt 2) ^ k := by
    rw [mul_pow, hck]
  calc c ^ (1 / (k : ℝ)) * Real.sqrt 2
      = ((c ^ (1 / (k : ℝ)) * Real.sqrt 2) ^ k) ^ (1 / (k : ℝ)) := by
        rw [one_div]
        exact (Real.pow_rpow_inv_natCast (by positivity) hk).symm
    _ = (c * Real.sqrt 2 ^ k) ^ (1 / (k : ℝ)) := by rw [← heq]
    _ ≤ R k ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)

/-- Extraction, lower side: eventual `c * (√2)^k ≤ R k` for some `c > 0`
(the shape of Erdős's 1947 probabilistic lower bound, not formalized here)
gives `√2 ≤ liminf R k ^ (1/k)`, provided the roots are eventually
bounded above (e.g. by `limsup_root_le`'s hypothesis). -/
theorem sqrt_two_le_liminf_root {R : ℕ → ℝ} {c B : ℝ} (hc : 0 < c)
    (hlow : ∀ᶠ k in atTop, c * Real.sqrt 2 ^ k ≤ R k)
    (hup : ∀ᶠ k in atTop, R k ^ (1 / (k : ℝ)) ≤ B) :
    Real.sqrt 2 ≤ liminf (fun k => R k ^ (1 / (k : ℝ))) atTop := by
  have htend : Tendsto (fun k : ℕ => c ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
    have hlim : Tendsto (fun k : ℕ => (1 : ℝ) / k) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have := Filter.Tendsto.rpow tendsto_const_nhds hlim (Or.inl hc.ne')
    simpa using this
  apply le_of_forall_pos_le_add
  intro ε hε
  have hle : Real.sqrt 2 - ε ≤ liminf (fun k => R k ^ (1 / (k : ℝ))) atTop := by
    apply Filter.le_liminf_of_le
    · exact Filter.IsCoboundedUnder.of_frequently_le (a := B) hup.frequently
    · have hev : ∀ᶠ k : ℕ in atTop, Real.sqrt 2 - ε ≤ c ^ (1 / (k : ℝ)) * Real.sqrt 2 := by
        have h2 : Tendsto (fun k : ℕ => c ^ (1 / (k : ℝ)) * Real.sqrt 2) atTop
            (𝓝 (1 * Real.sqrt 2)) := htend.mul tendsto_const_nhds
        have := h2.eventually (Ioi_mem_nhds (by linarith [Real.sqrt_nonneg 2] : Real.sqrt 2 - ε < 1 * Real.sqrt 2))
        exact this.mono fun k hk => le_of_lt hk
      filter_upwards [hlow, hev, eventually_ne_atTop 0] with k hk1 hk2 hk0
      exact le_trans hk2 (root_ge_of_ge_mul_pow hc hk0 hk1)

  linarith

/-- The two-sided bracket, abstract sequence form. -/
theorem bracket {R : ℕ → ℝ} (hR : ∀ k, 0 ≤ R k) {δ c : ℝ} (hc : 0 < c)
    (hup : ∀ᶠ k in atTop, R k ≤ Real.exp (-δ * k) * 4 ^ k)
    (hlow : ∀ᶠ k in atTop, c * Real.sqrt 2 ^ k ≤ R k) :
    Real.sqrt 2 ≤ liminf (fun k => R k ^ (1 / (k : ℝ))) atTop ∧
    limsup (fun k => R k ^ (1 / (k : ℝ))) atTop ≤ 4 * Real.exp (-δ) := by
  refine ⟨?_, limsup_root_le hR hup⟩
  apply sqrt_two_le_liminf_root hc hlow
  filter_upwards [hup, eventually_ne_atTop 0] with k hk hk0
  exact root_le_of_le_exp_mul_pow hk0 (hR k) hk

end RamseyBracket

#print axioms RamseyBracket.bracket
