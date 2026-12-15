import Mathlib.Data.Nat.Factorization.Basic

namespace Hickerson373

private lemma factorial_product_ne_zero (as : List ℕ) :
    (as.map Nat.factorial).prod ≠ 0 := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simpa only [List.map_cons, List.prod_cons] using
      Nat.mul_ne_zero (Nat.factorial_ne_zero a) ih

private lemma valuation_factorial_product (p : ℕ) (as : List ℕ) :
    ((as.map Nat.factorial).prod).factorization p =
      (as.map fun a => a.factorial.factorization p).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (factorial_product_ne_zero as),
      Finsupp.add_apply, ih]

/-- A finite array checked for these inequalities bounds every factorial list,
including lists with repeated factors. No monotonicity of the array is assumed. -/
theorem factorial_product_le_of_certificate
    (p A B C : ℕ) (table : ℕ → ℕ → ℕ)
    (hbase : ∀ b ≤ B, ∀ c ≤ C, 1 ≤ table b c)
    (hstep : ∀ a ≤ A, ∀ b ≤ B, ∀ c ≤ C,
      a.factorial.factorization 2 ≤ b → a.factorial.factorization p ≤ c →
      a.factorial * table (b-a.factorial.factorization 2) (c-a.factorial.factorization p)
        ≤ table b c)
    (as : List ℕ) (hs : ∀ a ∈ as, a ≤ A)
    (b c : ℕ) (hb : b ≤ B) (hc : c ≤ C)
    (hbCost : (as.map Nat.factorial).prod.factorization 2 ≤ b)
    (hcCost : (as.map Nat.factorial).prod.factorization p ≤ c) :
    (as.map Nat.factorial).prod ≤ table b c := by
  rw [valuation_factorial_product] at hbCost hcCost
  induction as generalizing b c with
  | nil => simpa using hbase b hb c hc
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons] at hbCost hcCost
    simp only [List.map_cons, List.prod_cons]
    have ht := ih (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (b-a.factorial.factorization 2) (c-a.factorial.factorization p)
      (by omega) (by omega) (by omega) (by omega)
    exact (Nat.mul_le_mul_left _ ht).trans
      (hstep a (hs a (List.mem_cons_self ..)) b hb c hc (by omega) (by omega))

lemma two_pow_dvd_double_factorial (m : ℕ) : 2 ^ m ∣ (2*m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=(2*m+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    have hm : 2 ∣ (2*m+1)+1 := ⟨m+1, by omega⟩
    have hl : 2^m ∣ (2*m+1)*(2*m).factorial :=
      ih.trans (dvd_mul_left _ _)
    simpa only [Nat.mul_comm (2^m) 2] using Nat.mul_dvd_mul hm hl

theorem factorial_argument_cap {a b : ℕ} (h : a.factorial.factorization 2 ≤ b) :
    a ≤ 2*b+1 := by
  have hd : 2 ^ (a/2) ∣ a.factorial :=
    (two_pow_dvd_double_factorial _).trans (Nat.factorial_dvd_factorial (by omega))
  have h2 := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero a)).1 hd
  omega

theorem four_hickerson_products :
    (9 : ℕ).factorial = ([7,3,3,2].map Nat.factorial).prod ∧
    (10 : ℕ).factorial = ([7,6].map Nat.factorial).prod ∧
    (10 : ℕ).factorial = ([7,5,3].map Nat.factorial).prod ∧
    (16 : ℕ).factorial = ([14,5,2].map Nat.factorial).prod := by decide

end Hickerson373

#print axioms Hickerson373.factorial_product_le_of_certificate

#print axioms Hickerson373.factorial_argument_cap
#print axioms Hickerson373.four_hickerson_products
