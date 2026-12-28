import EccentricPolyaWindow
import EccentricPolyaRows

namespace EccentricPolya.Window

/-- The external data for the specified row. The first option uses two
disk counts. The second pays on a strip by a polynomial trial space. -/
def Pays (F : ℕ → ℕ) (k : ℕ) (r μ : ℝ) (p : Panel) : Prop :=
  (p.w = k*1000000 ∧ k+F p.u < F p.t) ∨
  (p.t = 10000000000 ∧ ((1-r^2)*p.t ≤ (p.w:ℝ) →
    r^2*p.t ≤ (p.u:ℝ) → (1-r^2)*μ < 4*(k:ℝ)))

variable {F : ℕ → ℕ} {k a b : ℕ} {r μ : ℝ}

theorem walkSound {xs : List Panel} (ok : walk k a b xs = true)
    (pay : ∀ p ∈ xs, Pays F k r μ p)
    (start : (a:ℝ) ≤ r^2*b) (hr : 0 < r) (small : r < 1)
    (angular : r^3*μ ≤ (charge k:ℝ))
    (cut : ∀ t u : ℕ, r^2*t ≤ (u:ℝ) → k+F u < F t → 1000000*μ < 4*(t:ℝ)) :
    (1-r^2)*μ < 4*(k:ℝ) := by
  induction xs generalizing a b with
  | nil =>
    simp only [walk, decide_eq_true_eq] at ok
    exact chainSound (.finish ok.1 ok.2.1 ok.2.2) start hr small angular cut
  | cons p ps ih =>
    simp only [walk, Bool.and_eq_true, decide_eq_true_eq] at ok
    by_cases e : r^2*p.t ≤ (p.u:ℝ)
    · have hb : (0:ℝ) < b := by exact_mod_cast ok.1.1
      have reach : (b:ℝ)*p.t ≤ (a:ℝ)*p.t+(b:ℝ)*p.w := by exact_mod_cast ok.1.2
      have h : (1-r^2)*p.t ≤ (p.w:ℝ) := by
        apply le_of_mul_le_mul_right _ hb
        linarith only [reach,mul_le_mul_of_nonneg_right start (Nat.cast_nonneg p.t)]
      rcases pay p List.mem_cons_self with ⟨hw,hf⟩ | ⟨_,trial⟩
      · have hw' : (p.w:ℝ) = (k:ℝ)*1000000 := by exact_mod_cast hw
        have hp : 0 < 1-r^2 := by nlinarith
        linarith only [hw',h,mul_lt_mul_of_pos_right (cut p.t p.u e hf) hp]
      · exact trial h e
    · exact ih ok.2 (fun q hq => pay q (List.mem_cons_of_mem _ hq)) (le_of_not_ge e)

theorem through300 (lo : 10 ≤ k) (hi : k < 301)
    (hr : 0 < r) (small : r < 1)
    (angular : r^3*μ ≤ (charge k:ℝ))
    (cut : ∀ t u : ℕ, r^2*t ≤ (u:ℝ) → k+F u < F t → 1000000*μ < 4*(t:ℝ))
    (data : ∀ xs, rows[k-10]? = some xs → ∀ p ∈ xs, Pays F k r μ p) :
    (1-r^2)*μ < 4*(k:ℝ) := by
  obtain ⟨xs,eq,ok⟩ := allRows k lo hi
  exact walkSound ok (data xs eq) (by simpa using sq_nonneg r) hr small angular cut

end EccentricPolya.Window
#print axioms EccentricPolya.Window.through300
