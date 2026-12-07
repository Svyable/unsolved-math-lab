import Mathlib

/-!
An abstract split-lattice cancellation lemma. The hypotheses explicitly supply
a split inclusion, an isotropic sublattice, and representability of integral
linear functionals. No topology or primitive saturation is encoded here.
Candidate formalization: not yet kernel-checked.
-/

namespace Topology4D

theorem characteristic_annihilator_split
    {L P : Type*} [AddCommGroup L] [AddCommGroup P]
    (q : L →+ (L →+ ℤ)) (i : P →+ L) (r : L →+ P)
    (hr : ∀ x : P, r (i x) = x)
    (hisot : ∀ x : P, q (i x) (i x) = 0)
    (hunimod : ∀ f : L →+ ℤ, ∃ u : L, q u = f)
    (k : L) (hk : ∀ x : L, (q k x - q x x) % 2 = 0) :
    ∃ k0 : L, (∀ x : L, (q k0 x - q x x) % 2 = 0) ∧
      (∀ x : P, q k0 (i x) = 0) := by
  let f : L →+ ℤ :=
    { toFun := fun x => q k (i (r x)) / 2
      map_zero' := by simp
      map_add' := by
        intro x y
        have hx := hk (i (r x))
        have hy := hk (i (r y))
        rw [hisot (r x), sub_zero] at hx
        rw [hisot (r y), sub_zero] at hy
        change q k (i (r (x + y))) / 2 =
          q k (i (r x)) / 2 + q k (i (r y)) / 2
        simp only [map_add]
        omega }
  obtain ⟨u, hu⟩ := hunimod f
  refine ⟨k - u - u, ?_, ?_⟩
  · intro x
    have hx := hk x
    simp only [map_sub, AddMonoidHom.sub_apply]
    omega
  · intro x
    have h := congrArg (fun g : L →+ ℤ => g (i x)) hu
    change q u (i x) = q k (i (r (i x))) / 2 at h
    rw [hr] at h
    have hx := hk (i x)
    rw [hisot x, sub_zero] at hx
    simp only [map_sub, AddMonoidHom.sub_apply]
    omega

theorem lb007_square_adjustment (s : ℤ) (h : s % 8 = 0) :
    ∃ n : ℤ, s + 8 * n = 304 := by
  refine ⟨(304 - s) / 8, ?_⟩
  omega

end Topology4D
