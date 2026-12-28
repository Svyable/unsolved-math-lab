import EccentricPolyaAngular
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace EccentricPolya.Analytic
variable {a b : ℝ}

/-- Coercivity in every coordinate, uniformly in degree. -/
theorem coordinate (hb : 0 ≤ b) (ha : b ≤ a) (x : ℕ → ℝ) (n : ℕ) :
    0 ≤ (edges a b x n).1 ∧
    ∀ j, j < n → (a-b)*(x j)^2 ≤ (edges a b x n).1 := by
  induction n with
  | zero => simp [edges]
  | succ n ih =>
    have gain : (a-b)*(x n)^2 ≤ a*((x n)^2+(x (n+1))^2)-2*b*x n*x (n+1) := by
      linarith only [mul_nonneg hb (sq_nonneg (x n - x (n+1))),
        mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (x (n+1)))]
    have h0 := mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (x n))
    simp only [edges]
    refine ⟨add_nonneg ih.1 (h0.trans gain),?_⟩
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with e|l
    · subst j; linarith only [ih.1,gain]
    · linarith only [ih.2 j l,h0,gain]

theorem gram (hb : 0 ≤ b) (ha : b < a) {n : ℕ}
    (z : Coeff (n+1) × Coeff n) (ne : z ≠ 0) :
    0 < weight a b n (cosine z) + weight a b n (sine z) := by
  have h (x : ℕ → ℝ) : 0 ≤ weight a b n x ∧
      ∀ j, j ≤ n → (a-b)*(x j)^2 ≤ weight a b n x := by
    obtain ⟨l,u⟩ := coordinate hb ha.le x n
    have e := mul_nonneg (hb.trans ha.le) (sq_nonneg (x n))
    unfold weight
    refine ⟨add_nonneg l e,?_⟩
    intro j hj
    rcases hj.eq_or_lt with eq|lt
    · subst j; linarith [mul_nonneg hb (sq_nonneg (x n))]
    · linarith [u j lt]
  by_contra! bad
  have van (j : ℕ) (hj : j ≤ n) : cosine z j = 0 ∧ sine z j = 0 := by
    have c := h (cosine z)
    have s := h (sine z)
    constructor
    · by_contra hn
      linarith only [bad,c.2 j hj,s.1,mul_pos (sub_pos.mpr ha) (sq_pos_of_ne_zero hn)]
    · by_contra hn
      linarith only [bad,s.2 j hj,c.1,mul_pos (sub_pos.mpr ha) (sq_pos_of_ne_zero hn)]
  apply ne
  apply Prod.ext
  · funext i
    simpa [cosine,i.isLt] using (van i.val (by omega)).1
  · funext i
    simpa [sine,i.isLt] using (van (i.val+1) (by omega)).2

/-- Supply Angular.pos from the existing radialMass comparison. -/
theorem angularPos {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (inside : d < 1-r)
    {n : ℕ} {z : Coeff (n+1) × Coeff n} (ne : z ≠ 0) {M : ℝ}
    (radialMass : r * (weight (1-d^2-r^2) (2*r*d) n (cosine z) +
      weight (1-d^2-r^2) (2*r*d) n (sine z)) ≤ 2*M) : 0 < M := by
  have ha : 2*r*d < 1-d^2-r^2 := by
    linarith only [mul_pos (show 0 < 1-r-d by linarith) (show 0 < 1+r+d by positivity)]
  linarith only [radialMass,mul_pos hr (gram (by positivity) ha z ne)]

/-- On the concentric r=1/2 ring the pure top angular mode has
area-normalized quotient 2 log(2) n². Already too large at k=301. -/
theorem angularObstruction (k : ℕ) (hk : 301 ≤ k) :
    4*(k:ℝ) < 2*Real.log 2*(((k+1)/2:ℕ):ℝ)^2 := by
  have l := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at l
  have h : (1:ℝ) ≤ 2*Real.log 2 := by linarith
  have u : (k:ℝ) ≤ 2*(((k+1)/2:ℕ):ℝ) := by
    exact_mod_cast (show k ≤ 2*((k+1)/2) by omega)
  have v : (301:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (((k+1)/2:ℕ):ℝ)),
    sq_nonneg ((((k+1)/2:ℕ):ℝ)-4)]

end EccentricPolya.Analytic
#print axioms EccentricPolya.Analytic.angularPos
#print axioms EccentricPolya.Analytic.angularObstruction
