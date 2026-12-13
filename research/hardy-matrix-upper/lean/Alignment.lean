module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

open scoped BigOperators
namespace HardyAlignment

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def gate (s : Finset ι) (i : ι) : ℝ := if i ∈ s then 1 else 0

lemma sum_gate (s : Finset ι) (f : ι → ℝ) :
    (∑ i, gate s i * f i) = ∑ i ∈ s, f i := by
  have hs : Finset.univ.filter (fun i => i ∈ s) = s := by ext i; simp
  rw [← hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp [gate, hi, hs]

theorem gated_overlap_le (p : ι → ι → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hr : ∀ i, (∑ j, p i j) ≤ 1) (hc : ∀ j, (∑ i, p i j) ≤ 1)
    (s t : Finset ι) (hn : s ⊆ t ∨ t ⊆ s) :
    (∑ i, ∑ j, gate s i * (gate t j * p i j)) ≤ ∑ i, gate s i * gate t i := by
  simp_rw [← Finset.mul_sum, sum_gate]
  rcases hn with h | h
  · apply Finset.sum_le_sum
    intro i hi
    have hh : (∑ j ∈ t, p i j) ≤ ∑ j, p i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hp i j)
    simpa [gate, h hi] using hh.trans (hr i)
  · rw [Finset.sum_comm]
    have hh : (∑ i ∈ s, gate t i) = ∑ i ∈ t, gate t i := by
      apply Eq.symm
      apply Finset.sum_subset h
      intro i _ hi
      simp [gate, hi]
    rw [hh]
    apply Finset.sum_le_sum
    intro j hj
    have hi : (∑ i ∈ s, p i j) ≤ ∑ i, p i j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hp i j)
    simpa [gate, hj] using hi.trans (hc j)

omit [DecidableEq ι] in
theorem abs_mul_overlap_substochastic (u v : ι → ι → ℝ)
    (ur : ∀ i, (∑ j, (u i j)^2) = 1) (vr : ∀ i, (∑ j, (v i j)^2) = 1)
    (uc : ∀ j, (∑ i, (u i j)^2) = 1) (vc : ∀ j, (∑ i, (v i j)^2) = 1) :
    (∀ i j, 0 ≤ |u i j * v i j|) ∧
      (∀ i, (∑ j, |u i j * v i j|) ≤ 1) ∧
      (∀ j, (∑ i, |u i j * v i j|) ≤ 1) := by
  have h : ∀ i j, |u i j * v i j| ≤ ((u i j)^2 + (v i j)^2) / 2 := by
    intro i j
    have hu : |u i j| ^ 2 = (u i j)^2 := sq_abs _
    have hv : |v i j| ^ 2 = (v i j)^2 := sq_abs _
    rw [abs_mul]
    nlinarith [sq_nonneg (|u i j| - |v i j|)]
  refine ⟨fun _ _ => abs_nonneg _, ?_, ?_⟩
  · intro i
    calc
      _ ≤ ∑ j, ((u i j)^2 + (v i j)^2) / 2 := Finset.sum_le_sum fun j _ => h i j
      _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, ur, vr]; norm_num
  · intro j
    calc
      _ ≤ ∑ i, ((u i j)^2 + (v i j)^2) / 2 := Finset.sum_le_sum fun i _ => h i j
      _ = 1 := by rw [← Finset.sum_div, Finset.sum_add_distrib, uc, vc]; norm_num

variable {κ τ : Type*} [Fintype κ] [Fintype τ]

omit [DecidableEq ι] in
private lemma swap_blocks (f : ι → ι → κ → τ → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  calc
    _ = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- Nonnegative mixtures of comparable gates dominate any substochastic coupling. -/
theorem layered_overlap_le (p : ι → ι → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (hr : ∀ i, (∑ j, p i j) ≤ 1) (hc : ∀ j, (∑ i, p i j) ≤ 1)
    (S : κ → Finset ι) (T : τ → Finset ι)
    (α : κ → ℝ) (β : τ → ℝ) (ha : ∀ k, 0 ≤ α k) (hb : ∀ l, 0 ≤ β l)
    (hn : ∀ k l, S k ⊆ T l ∨ T l ⊆ S k) :
    (∑ i, ∑ j, (∑ k, α k * gate (S k) i) *
        (∑ l, β l * gate (T l) j) * p i j) ≤
      ∑ i, (∑ k, α k * gate (S k) i) * (∑ l, β l * gate (T l) i) := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [swap_blocks]
  calc
    _ = ∑ k, ∑ l, (α k * β l) *
        (∑ i, ∑ j, gate (S k) i * (gate (T l) j * p i j)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_assoc, mul_left_comm, mul_comm]
    _ ≤ ∑ k, ∑ l, (α k * β l) * (∑ i, gate (S k) i * gate (T l) i) := by
      exact Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ =>
        mul_le_mul_of_nonneg_left (gated_overlap_le p hp hr hc (S k) (T l) (hn k l))
          (mul_nonneg (ha k) (hb l))))
    _ = _ := by
      simp only [Finset.mul_sum]
      let f := fun i k l => α k * β l * (gate (S k) i * gate (T l) i)
      change (∑ k, ∑ l, ∑ i, f i k l) = _
      calc
        _ = ∑ l, ∑ k, ∑ i, f i k l := Finset.sum_comm
        _ = ∑ l, ∑ i, ∑ k, f i k l :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ i, ∑ l, ∑ k, f i k l := Finset.sum_comm
        _ = _ := by simp only [f, mul_assoc, mul_left_comm]

/-- Alignment with signed overlaps once the two nonnegative spectra are given as layers. -/
theorem signed_layered_overlap (u v : ι → ι → ℝ)
    (ur : ∀ i, (∑ j, (u i j)^2) = 1) (vr : ∀ i, (∑ j, (v i j)^2) = 1)
    (uc : ∀ j, (∑ i, (u i j)^2) = 1) (vc : ∀ j, (∑ i, (v i j)^2) = 1)
    (S : κ → Finset ι) (T : τ → Finset ι)
    (α : κ → ℝ) (β : τ → ℝ) (ha : ∀ k, 0 ≤ α k) (hb : ∀ l, 0 ≤ β l)
    (hn : ∀ k l, S k ⊆ T l ∨ T l ⊆ S k) (x y : ι → ℝ)
    (hx : ∀ i, x i = ∑ k, α k * gate (S k) i)
    (hy : ∀ i, y i = ∑ l, β l * gate (T l) i) :
    |∑ i, ∑ j, x i * y j * (u i j * v i j)| ≤ ∑ i, x i * y i := by
  have hg (s : Finset ι) (i : ι) : 0 ≤ gate s i := by
    unfold gate
    split <;> norm_num
  have nx i : 0 ≤ x i := hx i ▸ Finset.sum_nonneg (fun k _ => mul_nonneg (ha k) (hg _ _))
  have ny i : 0 ≤ y i := hy i ▸ Finset.sum_nonneg (fun l _ => mul_nonneg (hb l) (hg _ _))
  obtain ⟨hp, hr, hc⟩ := abs_mul_overlap_substochastic u v ur vr uc vc
  calc
    _ ≤ ∑ i, |∑ j, x i * y j * (u i j * v i j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, x i * y j * |u i j * v i j| := by
      apply Finset.sum_le_sum
      intro i _
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro j _
      rw [abs_mul, abs_of_nonneg (mul_nonneg (nx i) (ny j))]
    _ ≤ _ := by
      simp_rw [hx, hy]
      exact layered_overlap_le _ hp hr hc S T α β ha hb hn

def initialSegment (n k : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i => (i : ℕ) ≤ k)

lemma prefix_nested (n k l : ℕ) : initialSegment n k ⊆ initialSegment n l ∨ initialSegment n l ⊆ initialSegment n k := by
  rcases le_total k l with h | h
  · left
    intro i hi
    simp only [initialSegment, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans h
  · right
    intro i hi
    simp only [initialSegment, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans h

lemma prefix_weight_reconstruct {n : ℕ} (a : ℕ → ℝ) (ha : a n = 0) (i : Fin n) :
    a i = ∑ k : Fin n, (a k - a ((k : ℕ) + 1)) * gate (initialSegment n k) i := by
  have htel : ∑ j ∈ Finset.Ico (i : ℕ) n, (a j - a (j+1)) = a i := by
    rw [Finset.sum_Ico_eq_sub _ i.isLt.le, Finset.sum_range_sub', Finset.sum_range_sub', ha]
    linarith
  rw [← htel]
  simp only [gate, initialSegment, Finset.mem_filter, Finset.mem_univ, true_and, mul_ite, mul_one, mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if (i : ℕ) ≤ j then a j - a (j + 1) else 0)]
  rw [← Finset.sum_filter]
  have he : (Finset.range n).filter (fun j => (i : ℕ) ≤ j) = Finset.Ico (i : ℕ) n := by
    ext j
    simp [and_comm]
  rw [he]

/-- The ordered real overlap inequality, with spectra padded by zero at n. -/
theorem ordered_overlap {n : ℕ} (a b : ℕ → ℝ) (ha : Antitone a) (hb : Antitone b)
    (han : a n = 0) (hbn : b n = 0) (u v : Fin n → Fin n → ℝ)
    (ur : ∀ i, (∑ j, (u i j)^2) = 1) (vr : ∀ i, (∑ j, (v i j)^2) = 1)
    (uc : ∀ j, (∑ i, (u i j)^2) = 1) (vc : ∀ j, (∑ i, (v i j)^2) = 1) :
    |∑ i : Fin n, ∑ j : Fin n, a i * b j * (u i j * v i j)| ≤ ∑ i : Fin n, a i * b i := by
  exact signed_layered_overlap u v ur vr uc vc
    (fun k : Fin n => initialSegment n k) (fun k : Fin n => initialSegment n k)
    (fun k : Fin n => a k - a ((k : ℕ)+1)) (fun k : Fin n => b k - b ((k : ℕ)+1))
    (fun k => sub_nonneg.mpr (ha (Nat.le_succ k)))
    (fun k => sub_nonneg.mpr (hb (Nat.le_succ k)))
    (fun k l => prefix_nested n k l) (fun i => a i) (fun i => b i)
    (prefix_weight_reconstruct a han) (prefix_weight_reconstruct b hbn)

end HardyAlignment

#print axioms HardyAlignment.gated_overlap_le
#print axioms HardyAlignment.abs_mul_overlap_substochastic
#print axioms HardyAlignment.layered_overlap_le
#print axioms HardyAlignment.signed_layered_overlap
#print axioms HardyAlignment.ordered_overlap
