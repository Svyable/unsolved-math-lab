module
public import Lean
@[expose] public section

namespace OddWallDescent

/-- A permutation of three sheets has a cycle of odd length, one or three. -/
theorem fixed_or_third_fixed (f : Fin 3 → Fin 3) (hf : Function.Injective f) :
    (∃ i, f i = i) ∨ ∃ i, f (f (f i)) = i := by
  by_cases h : ∃ i, f i = i
  · exact Or.inl h
  · right
    have h0 : (f 0).val ≠ 0 := fun he => h ⟨0, Fin.ext he⟩
    have h1 : (f 1).val ≠ 1 := fun he => h ⟨1, Fin.ext he⟩
    have h2 : (f 2).val ≠ 2 := fun he => h ⟨2, Fin.ext he⟩
    have h01 : (f 0).val ≠ (f 1).val := by
      intro he
      have hh := hf (Fin.ext he)
      exact (by decide : (0 : Fin 3) ≠ 1) hh
    have h02 : (f 0).val ≠ (f 2).val := by
      intro he
      have hh := hf (Fin.ext he)
      exact (by decide : (0 : Fin 3) ≠ 2) hh
    have h12 : (f 1).val ≠ (f 2).val := by
      intro he
      have hh := hf (Fin.ext he)
      exact (by decide : (1 : Fin 3) ≠ 2) hh
    have h0lt := (f 0).isLt
    have h1lt := (f 1).isLt
    have h2lt := (f 2).isLt
    have hd : ((f 0).val = 1 ∧ (f 1).val = 2 ∧ (f 2).val = 0) ∨
        ((f 0).val = 2 ∧ (f 1).val = 0 ∧ (f 2).val = 1) := by omega
    refine ⟨0, ?_⟩
    rcases hd with ⟨a,b,c⟩ | ⟨a,b,c⟩
    · have a' : f 0 = 1 := Fin.ext a
      have b' : f 1 = 2 := Fin.ext b
      have c' : f 2 = 0 := Fin.ext c
      rw [a', b', c']
    · have a' : f 0 = 2 := Fin.ext a
      have b' : f 1 = 0 := Fin.ext b
      have c' : f 2 = 1 := Fin.ext c
      rw [a', c', b']

/-- A reversing loop cannot act on three sheets if neither that loop nor its
third power may fix a sheet. The orientation-character and covering-space
interpretation supplies these two no-fixed-point obligations. -/
theorem no_reversing_loop_on_three_sheets (f : Fin 3 → Fin 3)
    (hf : Function.Injective f)
    (h1 : ∀ i, f i ≠ i) (h3 : ∀ i, f (f (f i)) ≠ i) : False := by
  rcases fixed_or_third_fixed f hf with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact h1 i hi
  · exact h3 i hi

end OddWallDescent
#print axioms OddWallDescent.fixed_or_third_fixed
#print axioms OddWallDescent.no_reversing_loop_on_three_sheets
