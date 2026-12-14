/-
Uniform elementary effective smooth-Pell index bound.
Combines a finite-state rank existence argument with the exact rank
valuation budget. No rank table or primitive-divisor theorem assumed.
-/
import PellRankBudget

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

open scoped BigOperators

namespace Erdos649UniformPell
open Erdos649PellBudget

variable {a : ℕ} (ha : 1 < a)

/-- Two equal Pell states modulo r give a zero imaginary coordinate
at their index difference. -/
theorem difference_hit (r i j : ℕ) (hij : i ≤ j)
    (hx : (V ha i : ZMod r) = (V ha j : ZMod r))
    (hy : (U ha i : ZMod r) = (U ha j : ZMod r)) :
    r ∣ U ha (j-i) := by
  have h := Pell.yz_sub ha (m:=j) (n:=i) hij
  have hc := congrArg (fun z : ℤ => (z : ZMod r)) h
  change (((Pell.yn ha (j-i) : ℕ) : ℤ) : ZMod r) =
    (((Pell.xn ha i : ℕ) : ℤ)*(Pell.yn ha j : ℤ) -
      (Pell.xn ha j : ℤ)*(Pell.yn ha i : ℤ) : ℤ) at hc
  simp only [Int.cast_natCast, Int.cast_sub, Int.cast_mul] at hc
  change (U ha (j-i) : ZMod r) =
    (V ha i : ZMod r)*(U ha j : ZMod r) -
      (V ha j : ZMod r)*(U ha i : ZMod r) at hc
  rw [hx,hy,sub_self] at hc
  exact (ZMod.natCast_eq_zero_iff _ _).mp hc

/-- Every prime has a positive hit among the first r² terms, by the
pigeonhole principle on pairs of residues. -/
theorem rank_exists_small (r : ℕ) (hr : r.Prime) :
    ∃ t : ℕ, 0 < t ∧ t ≤ r*r ∧ r ∣ U ha t := by
  let _ : NeZero r := ⟨hr.ne_zero⟩
  by_contra! h
  let f : Fin (r*r+1) → ZMod r × ZMod r :=
    fun i => ((V ha i.val : ZMod r),(U ha i.val : ZMod r))
  have hinj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    by_contra hne
    have hx : (V ha i.val : ZMod r) = (V ha j.val : ZMod r) :=
      congrArg Prod.fst he
    have hy : (U ha i.val : ZMod r) = (U ha j.val : ZMod r) :=
      congrArg Prod.snd he
    have hi := i.isLt
    have hj := j.isLt
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact h (j.val-i.val) (by omega) (by omega)
        (difference_hit ha r i.val j.val hij.le hx hy)
    · exact h (i.val-j.val) (by omega) (by omega)
        (difference_hit ha r j.val i.val hji.le hx.symm hy.symm)
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin,Fintype.card_prod,ZMod.card r] at hc
  omega

def budget (B : ℕ) : ℕ :=
  ∏ t ∈ Finset.Icc 1 (B*B), U ha t

theorem budget_pos (B : ℕ) : 0 < budget ha B := by
  apply Nat.pos_of_ne_zero
  unfold budget
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  exact (U_pos ha t (Finset.mem_Icc.mp ht).1).ne'

theorem budget_certificate (B : ℕ) (r : ℕ) (hr : r.Prime) (hrB : r ≤ B) :
    ∃ t : ℕ, 0 < t ∧ r ∣ U ha t ∧
      (U ha t).factorization r ≤ (budget ha B).factorization r := by
  obtain ⟨t,ht,htb,htr⟩ := rank_exists_small ha r hr
  have hmem : t ∈ Finset.Icc 1 (B*B) :=
    Finset.mem_Icc.mpr ⟨ht,htb.trans (Nat.mul_le_mul hrB hrB)⟩
  have hd : U ha t ∣ budget ha B := by
    unfold budget
    exact Finset.dvd_prod_of_mem (fun i => U ha i) hmem
  exact ⟨t,ht,htr,((Nat.factorization_le_iff_dvd (U_pos ha t ht).ne'
    (budget_pos ha B).ne').mpr hd) r⟩

/-- Uniform divisibility budget, requiring no supplied rank witnesses. -/
theorem universal_smooth_dvd (B n : ℕ) (hn : 0 < n)
    (hsm : (U ha n).maxPrimeFac ≤ B) :
    U ha n ∣ n*budget ha B :=
  smooth_index_dvd ha B (budget ha B) n (budget_pos ha B) hn hsm
    (budget_certificate ha B)

theorem V_ge_U (n : ℕ) : U ha n ≤ V ha n := by
  cases n with
  | zero => simp [U,V]
  | succ n =>
    have hD : a ≤ a*a-1 := by
      have h : a+1 ≤ a*a := by nlinarith
      omega
    change Pell.yn ha (n+1) ≤ Pell.xn ha (n+1)
    rw [Pell.yn_succ,Pell.xn_succ]
    change Pell.xn ha n + Pell.yn ha n*a ≤
      Pell.xn ha n*a + (a*a-1)*Pell.yn ha n
    apply Nat.add_le_add
    · exact Nat.le_mul_of_pos_right _ (by omega)
    · rw [mul_comm (Pell.yn ha n) a]
      exact Nat.mul_le_mul_right _ hD

theorem U_add_ge_mul (m n : ℕ) : U ha m * U ha n ≤ U ha (m+n) := by
  change U ha m * U ha n ≤ Pell.yn ha (m+n)
  rw [Pell.yn_add]
  calc
    U ha m*U ha n ≤ V ha m*U ha n := Nat.mul_le_mul_right _ (V_ge_U ha m)
    _ ≤ _ := Nat.le_add_right _ _

/-- A product of positive-index terms fits inside one term whose index
is one plus the sum of their indices. -/
theorem product_le_sum_index (s : Finset ℕ) :
    (∏ i ∈ s, U ha i) ≤ U ha (1+∑ i ∈ s,i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [U]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    calc
      U ha i * (∏ j ∈ s,U ha j) ≤ U ha i*U ha (1+∑ j ∈ s,j) :=
        Nat.mul_le_mul_left _ ih
      _ ≤ U ha (i+(1+∑ j ∈ s,j)) := U_add_ge_mul ha _ _
      _ = _ := by congr 1; omega

theorem U_pow_growth (m j : ℕ) : 2^j*U ha m ≤ U ha (m+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans (U_double ha (m+j))

theorem two_pow_gt_linear (s : ℕ) : 2*s+3 < 2^(s+3) := by
  induction s with
  | zero => decide
  | succ s ih =>
    have h : s+1+3 = (s+3)+1 := by omega
    rw [h,pow_succ]
    omega

/-- An explicit index bound independent of the initial Pell coordinate.
The finite sum is over 1,...,B², so this is polynomial in B. -/
theorem universal_smooth_index_bound (B n : ℕ) (hn : 0 < n)
    (hsm : (U ha n).maxPrimeFac ≤ B) :
    n ≤ 2*(1+∑ t ∈ Finset.Icc 1 (B*B),t)+2 := by
  let S := 1+∑ t ∈ Finset.Icc 1 (B*B),t
  let C := budget ha B
  let K := 2*S+2
  have hC : 0 < C := budget_pos ha B
  have hCU : C ≤ U ha S := product_le_sum_index ha _
  have hlin : 2*S+3 < 2^(S+3) := two_pow_gt_linear S
  have hcut : (K+1)*C < U ha (K+1) := by
    have he : K+1 = 2*S+3 := by dsimp [K]; omega
    have hsum : 2*S+3=S+(S+3) := by omega
    calc
      (K+1)*C = (2*S+3)*C := by rw [he]
      _ < 2^(S+3)*C := Nat.mul_lt_mul_of_pos_right hlin hC
      _ ≤ 2^(S+3)*U ha S := Nat.mul_le_mul_left _ hCU
      _ ≤ U ha (S+(S+3)) := U_pow_growth ha S (S+3)
      _ = U ha (K+1) := by rw [he,hsum]
  exact smooth_index_bound ha B C K n hC hn hsm (budget_certificate ha B) hcut

#print axioms difference_hit
#print axioms rank_exists_small
#print axioms budget_certificate
#print axioms universal_smooth_dvd
#print axioms V_ge_U
#print axioms U_add_ge_mul
#print axioms product_le_sum_index
#print axioms U_pow_growth
#print axioms two_pow_gt_linear
#print axioms universal_smooth_index_bound
end Erdos649UniformPell
