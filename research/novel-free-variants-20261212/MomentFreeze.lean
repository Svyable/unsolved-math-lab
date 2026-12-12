import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace NovelFreeVariants
theorem cubic_first_moment_freeze (N H d₁ d₂ d₃ : ℤ)
    (hN : 0 ≤ N)
    (h₂lo : -(3 * H^2) ≤ d₂) (h₂hi : d₂ ≤ 3 * H^2)
    (h₃lo : -(3 * H^3) ≤ d₃) (h₃hi : d₃ ≤ 3 * H^3)
    (hscale : 3*N*H^2 + H^3 < N^2)
    (hcollision : 3*N^2*d₁ + 3*N*d₂ + d₃ = 0) : d₁ = 0 := by
  have hlo : 0 ≤ N * (d₂ + 3*H^2) := mul_nonneg hN (by omega)
  have hhi : 0 ≤ N * (3*H^2 - d₂) := mul_nonneg hN (by omega)
  by_contra hne
  have hsplit : d₁ ≤ -1 ∨ 1 ≤ d₁ := by omega
  rcases hsplit with hneg | hpos
  · have hmul : 0 ≤ N^2 * (-d₁-1) := mul_nonneg (sq_nonneg N) (by omega)
    nlinarith only [hscale, hcollision, hhi, h₃hi, hmul]
  · have hmul : 0 ≤ N^2 * (d₁-1) := mul_nonneg (sq_nonneg N) (by omega)
    nlinarith only [hscale, hcollision, hlo, h₃lo, hmul]
theorem interval_square_cube_bounds (H x : ℤ) (hx : 0 ≤ x) (hxH : x ≤ H) :
    0 ≤ x^2 ∧ x^2 ≤ H^2 ∧ 0 ≤ x^3 ∧ x^3 ≤ H^3 := by
  have hH : 0 ≤ H := le_trans hx hxH
  have hp2 : 0 ≤ (H-x)*(H+x) := mul_nonneg (by omega) (by omega)
  have hp3 : 0 ≤ (H-x)*(H^2+H*x+x^2) :=
    mul_nonneg (by omega) (by
      have hHx := mul_nonneg hH hx
      nlinarith only [sq_nonneg H, sq_nonneg x, hHx])
  exact ⟨sq_nonneg x, by nlinarith only [hp2], pow_nonneg hx 3,
    by nlinarith only [hp3]⟩
theorem cubic_offset_sum_freeze (N H a b c d e f : ℤ)
    (hN : 0 ≤ N)
    (ha : 0 ≤ a ∧ a ≤ H) (hb : 0 ≤ b ∧ b ≤ H) (hc : 0 ≤ c ∧ c ≤ H)
    (hd : 0 ≤ d ∧ d ≤ H) (he : 0 ≤ e ∧ e ≤ H) (hf : 0 ≤ f ∧ f ≤ H)
    (hscale : 3*N*H^2 + H^3 < N^2)
    (hcollision : (N+a)^3+(N+b)^3+(N+c)^3 = (N+d)^3+(N+e)^3+(N+f)^3) :
    a+b+c = d+e+f := by
  have hpa := interval_square_cube_bounds H a ha.1 ha.2
  have hpb := interval_square_cube_bounds H b hb.1 hb.2
  have hpc := interval_square_cube_bounds H c hc.1 hc.2
  have hpd := interval_square_cube_bounds H d hd.1 hd.2
  have hpe := interval_square_cube_bounds H e he.1 he.2
  have hpf := interval_square_cube_bounds H f hf.1 hf.2
  have hzero := cubic_first_moment_freeze N H
    (a+b+c-d-e-f) (a^2+b^2+c^2-d^2-e^2-f^2) (a^3+b^3+c^3-d^3-e^3-f^3)
    hN (by linarith only [hpa.1, hpb.1, hpc.1, hpd.2.1, hpe.2.1, hpf.2.1])
    (by linarith only [hpa.2.1, hpb.2.1, hpc.2.1, hpd.1, hpe.1, hpf.1])
    (by linarith only [hpa.2.2.1, hpb.2.2.1, hpc.2.2.1, hpd.2.2.2, hpe.2.2.2, hpf.2.2.2])
    (by linarith only [hpa.2.2.2, hpb.2.2.2, hpc.2.2.2, hpd.2.2.1, hpe.2.2.1, hpf.2.2.1])
    hscale (by linear_combination hcollision)
  omega
#print axioms cubic_first_moment_freeze
#print axioms interval_square_cube_bounds
#print axioms cubic_offset_sum_freeze
end NovelFreeVariants
