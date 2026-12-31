import Incidence

/-!
# Finite bridges toward the sharp overlap-repair constant

Status: written, unintegrated source toward constant `4`, pending Lean verification.
This file does not establish the global constant-`4` repair theorem. In particular,
the weighted pair/triple double count and the threshold-graph induction have not
been integrated here. The existing constant-`18` package is unchanged.

The first two lemmas retain the integer slack in a finite sum of floors. The
third lemma is the scalar step for adjoining an isolated or dominating vertex
in the weighted threshold graph.
-/

open scoped BigOperators

namespace Erdos783

/-- A reciprocal mass strictly below one leaves at least one unit of integer
slack in the corresponding sum of floors. -/
theorem floor_compensation_sum_le_pred (q : ℕ) (C : Finset ℕ)
    (hq : 0 < q) (hpos : ∀ c ∈ C, 0 < c)
    (hmass : (∑ c ∈ C, (1 : ℝ) / (c : ℝ)) < 1) :
    (∑ c ∈ C, q / c) ≤ q - 1 := by
  have hupper : ((∑ c ∈ C, q / c : ℕ) : ℝ) ≤
      ∑ c ∈ C, (q : ℝ) / (c : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun c hc => floor_upper (hpos c hc)
  have hlinear : (∑ c ∈ C, (q : ℝ) / (c : ℝ)) =
      (q : ℝ) * (∑ c ∈ C, (1 : ℝ) / (c : ℝ)) := by
    simp_rw [div_eq_mul_inv, one_mul]
    rw [Finset.mul_sum]
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hstrict : ((∑ c ∈ C, q / c : ℕ) : ℝ) < (q : ℝ) := by
    calc
      ((∑ c ∈ C, q / c : ℕ) : ℝ) ≤
          ∑ c ∈ C, (q : ℝ) / (c : ℝ) := hupper
      _ = (q : ℝ) * (∑ c ∈ C, (1 : ℝ) / (c : ℝ)) := hlinear
      _ < (q : ℝ) * 1 := mul_lt_mul_of_pos_left hmass hqR
      _ = (q : ℝ) := mul_one _
  have hstrictNat : (∑ c ∈ C, q / c) < q := by
    exact_mod_cast hstrict
  omega

private theorem succ_ratio_le_floor_add_one (N d : ℕ) (hd : 0 < d) :
    ((N : ℝ) + 1) / (d : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
  have hupper : N < (N / d + 1) * d := by
    calc
      N = d * (N / d) + N % d := (Nat.div_add_mod N d).symm
      _ < d * (N / d) + d := Nat.add_lt_add_left (Nat.mod_lt N hd) _
      _ = (N / d + 1) * d := by ring
  have hsuccessor : N + 1 ≤ (N / d + 1) * d := by omega
  have hupperR : (N : ℝ) + 1 ≤ (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by
    exact_mod_cast hsuccessor
  exact (div_le_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).2 hupperR

/-- For a positive denominator `d ≤ N`, the floors contributed by a reciprocal
mass below one can be charged against twice the main floor, retaining the finite
`N + 1` improvement. For an overlap pair, instantiate `d` with the product of its
two denominators. -/
theorem compensated_pair_floor_bound (N d : ℕ) (C : Finset ℕ)
    (hd : 0 < d) (hdN : d ≤ N) (hpos : ∀ c ∈ C, 0 < c)
    (hmass : (∑ c ∈ C, (1 : ℝ) / (c : ℝ)) < 1) :
    ((N : ℝ) + 1) / (d : ℝ) ≤ 2 * ((N / d : ℕ) : ℝ) -
      ((∑ c ∈ C, (N / d) / c : ℕ) : ℝ) := by
  have hq : 0 < N / d := Nat.div_pos hdN hd
  have hpred := floor_compensation_sum_le_pred (N / d) C hq hpos hmass
  have hcount : (∑ c ∈ C, (N / d) / c) + 1 ≤ N / d := by omega
  have hcountR : ((∑ c ∈ C, (N / d) / c : ℕ) : ℝ) + 1 ≤
      ((N / d : ℕ) : ℝ) := by
    exact_mod_cast hcount
  have hratio := succ_ratio_le_floor_add_one N d hd
  linarith

/-- Scalar step for the isolated/dominating vertex decomposition of a weighted
threshold graph. It is a local inequality, not the graph induction itself. -/
theorem threshold_vertex_step (M w c : ℝ)
    (hM : 0 ≤ M) (hw : 0 ≤ w) (hc : 0 ≤ c) (hcM : c ≤ M) :
    (min M (w + c)) ^ 2 ≤ c ^ 2 + 2 * w * M := by
  rcases le_total M (w + c) with hcase | hcase
  · rw [min_eq_left hcase]
    have hslack : 0 ≤ w - (M - c) := by linarith
    have htwo := mul_nonneg hslack (add_nonneg hM hc)
    have hthree := mul_nonneg hw (sub_nonneg.mpr hcM)
    nlinarith
  · rw [min_eq_right hcase]
    have hslack := mul_nonneg hw (sub_nonneg.mpr hcase)
    nlinarith [sq_nonneg w]

#print axioms floor_compensation_sum_le_pred
#print axioms compensated_pair_floor_bound
#print axioms threshold_vertex_step

end Erdos783
