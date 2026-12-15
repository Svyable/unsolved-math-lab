import Ten

/-!
Exact Good and f3 definitions copied from the user's formal-conjectures
research/erdos-triple/Triple.lean at
493c3e827a32acf1d48e3c0b4da81e5c98a88cff. No theorem is imported from that file.
The bridge below proves equality with the independently checked Hall statement.
-/

namespace Erdos650Three

def Good (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.card = m →
  ∀ x : ℝ, 1 ≤ x →
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧
    (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
    (∀ i, a i ∣ b i)

noncomputable def f3 (m : ℕ) : ℕ := sSup {r : ℕ | Good m r}


theorem good_iff_scale (m r : ℕ) : Good m r ↔
    ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x →
        Erdos650.HasMatching A x (3 * (N : ℝ)) r := by
  constructor
  · intro h N A hcard hA x hx
    exact h N A (fun a ha => Finset.mem_Icc.mpr (hA a ha)) hcard x hx
  · intro h N A hA hcard x hx
    exact h N A hcard (fun a ha => Finset.mem_Icc.mp (hA ha)) x hx

theorem f3_eq_fScale (m : ℕ) : f3 m = Erdos650.fScale 3 m := by
  unfold f3 Erdos650.fScale
  congr 1
  ext r
  exact good_iff_scale m r

theorem f3_eq_self_of_le_ten (m : ℕ) (hm : m ≤ 10) : f3 m = m := by
  rw [f3_eq_fScale]
  exact Erdos650.fScale_three_eq_of_le_ten m hm

theorem f3_ten : f3 10 = 10 :=
  f3_eq_self_of_le_ten 10 (by decide)

/-- At an integer start equal to the modulus, the open upper endpoint
excludes the fourth multiple. There are exactly two available neighbors. -/
theorem strict_endpoint_control :
    ((Finset.Ioo 10 (10+3*10)).filter (fun b : ℕ => 10 ∣ b)) = {20,30} := by
  decide

#print axioms good_iff_scale
#print axioms f3_eq_fScale
#print axioms f3_eq_self_of_le_ten
#print axioms f3_ten
#print axioms strict_endpoint_control
end Erdos650Three
