import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max

open scoped BigOperators
open Finset

namespace Hickerson373

def vp (p n : ℕ) : ℕ := n.factorization p

lemma vp_mul {p a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    vp p (a*b) = vp p a + vp p b := by
  simp [vp, Nat.factorization_mul ha hb]

lemma vp_factorial_split {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    vp p (a.factorial * b.factorial) ≤ vp p (a+b).factorial := by
  exact (Nat.Prime.pow_dvd_iff_le_factorization hp (Nat.factorial_ne_zero _)).mp
    (dvd_trans (Nat.ordProj_dvd _ _) (Nat.factorial_mul_factorial_dvd_factorial_add a b))

lemma vp_sub_slot {p n i j : ℕ} (hp : p.Prime) (hi : i < n) (hj : j < n)
    (hij : i ≠ j) (hmax : vp p (n-i) ≤ vp p (n-j)) :
    vp p (n-i) ≤ vp p (max i j - min i j) := by
  have hi0 : n-i ≠ 0 := by omega
  have hj0 : n-j ≠ 0 := by omega
  have hI := (hp.pow_dvd_iff_le_factorization hi0).2 (le_refl (vp p (n-i)))
  have hJ := (hp.pow_dvd_iff_le_factorization hj0).2 hmax
  rcases lt_or_gt_of_ne hij with h | h
  · have he : max i j - min i j = (n-i) - (n-j) := by
      rw [max_eq_right h.le, min_eq_left h.le]
      omega
    rw [he]
    exact (hp.pow_dvd_iff_le_factorization (by omega)).1 (Nat.dvd_sub hI hJ)
  · have he : max i j - min i j = (n-j) - (n-i) := by
      rw [max_eq_left h.le, min_eq_right h.le]
      omega
    rw [he]
    exact (hp.pow_dvd_iff_le_factorization (by omega)).1 (Nat.dvd_sub hJ hI)

lemma vp_factorial_sum (p j : ℕ) :
    (∑ i ∈ range j, vp p (i+1)) = vp p j.factorial := by
  induction j with
  | zero => simp [vp]
  | succ j ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ, vp_mul (by omega) (Nat.factorial_ne_zero _)]
    exact Nat.add_comm _ _

lemma vp_factorial_rev (p j : ℕ) :
    (∑ i ∈ range j, vp p (j-i)) = vp p j.factorial := by
  rw [← vp_factorial_sum]
  calc
    _ = ∑ i ∈ range j, vp p ((j-1-i)+1) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      congr 1
      omega
    _ = _ := sum_range_reflect (fun i => vp p (i+1)) j

theorem block_max_slot {p n d : ℕ} (hp : p.Prime) (hd : 0 < d) (hn : d ≤ n) :
    ∃ j < d, vp p (∏ i ∈ range d, (n-i)) ≤ vp p (n-j) + vp p (d-1).factorial := by
  classical
  obtain ⟨j, hj, hmax⟩ := exists_max_image (range d) (fun i => vp p (n-i))
    (⟨0, mem_range.2 hd⟩ : (range d).Nonempty)
  have hjd := mem_range.mp hj
  let t := d-(j+1)
  have ht : d = (j+1)+t := by dsimp [t]; omega
  have ht' : j+t = d-1 := by omega
  refine ⟨j,hjd,?_⟩
  have hfac : vp p (∏ i ∈ range d, (n-i)) = ∑ i ∈ range d, vp p (n-i) := by
    unfold vp
    apply Nat.factorization_prod_apply
    intro i hi
    have := mem_range.mp hi
    omega
  rw [hfac]
  have hsplit :
      (∑ i ∈ range d, vp p (n-i)) =
        (∑ i ∈ range j, vp p (n-i)) + vp p (n-j) +
          ∑ i ∈ range t, vp p (n-(j+1+i)) := by
    calc
      _ = ∑ i ∈ range ((j+1)+t), vp p (n-i) := by rw [← ht]
      _ = _ := by rw [sum_range_add, sum_range_succ]
  have hl : (∑ i ∈ range j, vp p (n-i)) ≤ vp p j.factorial := by
    rw [← vp_factorial_rev]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    simpa [max_eq_right hi'.le, min_eq_left hi'.le] using
      vp_sub_slot hp (by omega : i<n) (by omega : j<n) (by omega : i ≠ j)
        (hmax i (mem_range.mpr (by omega)))
  have hr : (∑ i ∈ range t, vp p (n-(j+1+i))) ≤ vp p t.factorial := by
    rw [← vp_factorial_sum]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have hij : j < j+1+i := by omega
    have he : j+1+i-j = i+1 := by omega
    simpa [max_eq_left hij.le, min_eq_right hij.le, he] using
      vp_sub_slot hp (by omega : j+1+i<n) (by omega : j<n) (by omega : j+1+i ≠ j)
        (hmax (j+1+i) (mem_range.mpr (by omega)))
  have hf : vp p j.factorial + vp p t.factorial ≤ vp p (d-1).factorial := by
    rw [← vp_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), ← ht']
    exact vp_factorial_split hp j t
  rw [hsplit]
  omega

end Hickerson373

#print axioms Hickerson373.block_max_slot


namespace Hickerson373

theorem block_forces_prime_power_slot {p n d c : ℕ}
    (hp : p.Prime) (hd : 0 < d) (hn : d ≤ n)
    (hc : c ≤ vp p (∏ i ∈ range d, (n-i))) :
    ∃ j < d, p ^ (c - vp p (d-1).factorial) ∣ n-j := by
  obtain ⟨j, hj, hbound⟩ := block_max_slot hp hd hn
  refine ⟨j, hj, (hp.pow_dvd_iff_le_factorization (by omega)).2 ?_⟩
  change c - vp p (d - 1).factorial ≤ vp p (n - j)
  omega

theorem block_dyadic_budget {n d k : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (hk : n < 2 ^ (k+1)) :
    vp 2 (∏ i ∈ range d, (n-i)) ≤ k + vp 2 (d-1).factorial := by
  obtain ⟨j, hj, hb⟩ := block_max_slot Nat.prime_two hd hn
  have hjp : 0 < n-j := by omega
  have hpow : 2 ^ (vp 2 (n-j)) ≤ n-j := by
    exact Nat.le_of_dvd hjp (Nat.ordProj_dvd _ _)
  have hv : vp 2 (n-j) ≤ k := by
    by_contra! h
    have hg : 2 ^ (k+1) ≤ 2 ^ (vp 2 (n-j)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  omega

end Hickerson373

#print axioms Hickerson373.block_forces_prime_power_slot
#print axioms Hickerson373.block_dyadic_budget

namespace Hickerson373

theorem cancel_top_factorial {n a : ℕ} (ha : a ≤ n) (as : List ℕ)
    (h : n.factorial = ((a::as).map Nat.factorial).prod) :
    (∏ i ∈ range (n-a), (n-i)) = (as.map Nat.factorial).prod := by
  have he := Nat.factorial_mul_descFactorial (Nat.sub_le n a)
  rw [show n-(n-a)=a by omega, Nat.descFactorial_eq_prod_range] at he
  simp only [List.map_cons, List.prod_cons] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a) (he.trans h)

theorem residual_factorial_budget {n a k : ℕ} (ha : a < n) (as : List ℕ)
    (h : n.factorial = ((a::as).map Nat.factorial).prod) (hk : n < 2^(k+1)) :
    vp 2 (as.map Nat.factorial).prod ≤ k + vp 2 (n-a-1).factorial := by
  rw [← cancel_top_factorial ha.le as h]
  exact block_dyadic_budget (by omega) (Nat.sub_le n a) hk

end Hickerson373

#print axioms Hickerson373.cancel_top_factorial
#print axioms Hickerson373.residual_factorial_budget
