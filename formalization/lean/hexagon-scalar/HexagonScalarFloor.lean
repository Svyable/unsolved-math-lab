import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HexagonScalar

noncomputable def envelope (v s t : ℝ) : ℝ :=
  min t (v * t^2 * Real.exp (v*(t-s)))

/-- At fixed scaled separation, the smallest allowed velocity gives the
largest scalar envelope. No differentiation or approximation is needed. -/
theorem envelope_le_floor {V v s t : ℝ} (hV : 0 < V) (hv : V ≤ v) (ht : 0 ≤ t)
    (hs : Real.exp 1 + 1 ≤ V*s) : envelope v s t ≤ envelope V s t := by
  unfold envelope
  apply le_min (min_le_left _ _)
  by_cases h : 1 ≤ V*(s-t)
  · have hq : (v-V)/V ≤ (v-V)*(s-t) := by
      apply (div_le_iff₀ hV).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h)]
    have hexp : v/V ≤ Real.exp ((v-V)*(s-t)) := calc
      v/V = (v-V)/V + 1 := by rw [sub_div, div_self hV.ne']; ring
      _ ≤ Real.exp ((v-V)/V) := Real.add_one_le_exp _
      _ ≤ _ := Real.exp_le_exp.mpr hq
    have hh : v ≤ V * Real.exp ((v-V)*(s-t)) := by
      simpa [mul_comm] using (div_le_iff₀ hV).1 hexp
    calc
      min t (v*t^2*Real.exp (v*(t-s))) ≤ v*t^2*Real.exp (v*(t-s)) := min_le_right _ _
      _ = v * (t^2 * Real.exp (v*(t-s))) := by ring
      _ ≤ (V * Real.exp ((v-V)*(s-t))) * (t^2 * Real.exp (v*(t-s))) :=
        mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      _ = V*t^2*Real.exp (V*(t-s)) := by
        rw [show (V * Real.exp ((v-V)*(s-t))) * (t^2 * Real.exp (v*(t-s))) =
          (V*t^2) * (Real.exp ((v-V)*(s-t)) * Real.exp (v*(t-s))) by ring,
          ← Real.exp_add, show (v-V)*(s-t)+v*(t-s) = V*(t-s) by ring]
  · have hq : Real.exp (V*(s-t)) ≤ V*t :=
      (Real.exp_le_exp.mpr (le_of_lt (lt_of_not_ge h))).trans (by linarith [lt_of_not_ge h])
    calc
      min t (v*t^2*Real.exp (v*(t-s))) ≤ t := min_le_left _ _
      _ = (t * Real.exp (V*(s-t))) * Real.exp (V*(t-s)) := by
        rw [mul_assoc, ← Real.exp_add, show V*(s-t)+V*(t-s)=0 by ring, Real.exp_zero, mul_one]
      _ ≤ (t * (V*t)) * Real.exp (V*(t-s)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq ht) (Real.exp_pos _).le
      _ = V*t^2*Real.exp (V*(t-s)) := by ring

open MeasureTheory

/-- Exact maximizing velocity for the real-line integral against any
nonnegative weight, stated as a lower integral to avoid side conditions. -/
theorem envelope_integral_greatest {V s : ℝ} (hV : 0 < V) (hs : Real.exp 1 + 1 ≤ V*s)
    (μ : Measure ℝ) (w : ℝ → ENNReal) :
    IsGreatest
      ((fun v : ℝ => ∫⁻ t, w t * ENNReal.ofReal (envelope v s |t|) ∂μ) '' Set.Ici V)
      (∫⁻ t, w t * ENNReal.ofReal (envelope V s |t|) ∂μ) := by
  refine ⟨⟨V, Set.mem_Ici.mpr le_rfl, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  apply lintegral_mono
  intro t
  change w t * ENNReal.ofReal (envelope v s |t|) ≤ w t * ENNReal.ofReal (envelope V s |t|)
  gcongr
  exact envelope_le_floor hV (Set.mem_Ici.mp hv) (abs_nonneg t) hs

end HexagonScalar

#print axioms HexagonScalar.envelope_le_floor
#print axioms HexagonScalar.envelope_integral_greatest
