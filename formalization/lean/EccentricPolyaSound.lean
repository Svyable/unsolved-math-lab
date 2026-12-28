import EccentricPolyaGram
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace EccentricPolya.Trial
noncomputable section

def value (z : Z) : ℝ := (z.p:ℝ)-z.n

theorem envelope {n i j : Nat} {e : Z} (ok : close n i j e = true) :
    -(target:ℝ) < (n:ℝ)*(value e - if i=j then (target:ℝ) else 0) ∧
    (n:ℝ)*(value e - if i=j then (target:ℝ) else 0) < target := by
  let b := e.n + (if i=j then target else 0)
  have h : n*((e.p-b)+(b-e.p)) < target := of_decide_eq_true ok
  have h₁ : n*e.p < target+n*b := by
    have := Nat.mul_le_mul_left n (show e.p ≤ (e.p-b)+(b-e.p)+b by omega)
    rw [Nat.mul_add n ((e.p-b)+(b-e.p))] at this
    omega
  have h₂ : n*b < target+n*e.p := by
    have := Nat.mul_le_mul_left n (show b ≤ (e.p-b)+(b-e.p)+e.p by omega)
    rw [Nat.mul_add n ((e.p-b)+(b-e.p))] at this
    omega
  have H₁ : (n:ℝ)*e.p < (target:ℝ)+n*b := by exact_mod_cast h₁
  have H₂ : (n:ℝ)*b < (target:ℝ)+n*e.p := by exact_mod_cast h₂
  unfold value
  dsimp [b] at H₁ H₂
  split <;> rename_i h' <;> simp only [h', ite_true, ite_false, Nat.cast_add, Nat.cast_zero] at H₁ H₂ <;>
    constructor <;> linarith only [H₁,H₂]

theorem positive {n : Nat} (A : Fin n → Fin n → ℝ)
    (bound : ∀ i j, -(target:ℝ) < (n:ℝ)*(A i j - if i=j then (target:ℝ) else 0) ∧
      (n:ℝ)*(A i j - if i=j then (target:ℝ) else 0) < target)
    (x : Fin n → ℝ) (nz : ∃ i, x i ≠ 0) :
    0 < ∑ i, ∑ j, A i j * x i * x j := by
  obtain ⟨u,hu⟩ := nz
  let T : ℝ := target
  let D := fun i j => (n:ℝ)*(A i j - if i=j then T else 0)
  let B := fun i j => (T+D i j)*(x i+x j)^2 + (T-D i j)*(x i-x j)^2
  have hn : ∀ i j, 0 ≤ B i j := by
    intro i j
    have h₁ : 0 < T+D i j := by have ht : -T < D i j := (bound i j).1; linarith
    have h₂ : 0 < T-D i j := sub_pos.mpr (bound i j).2
    unfold B
    positivity
  have hp : 0 < B u u := by
    have h₁ : 0 < T+D u u := by have ht : -T < D u u := (bound u u).1; linarith
    have h₂ : x u+x u ≠ 0 := by intro h; apply hu; linarith
    simpa only [B, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using
      mul_pos h₁ (sq_pos_of_ne_zero h₂)
  have pos : 0 < ∑ i, ∑ j, B i j := by
    have rows : ∀ i, 0 ≤ ∑ j, B i j := fun i => Finset.sum_nonneg fun j _ => hn i j
    exact Finset.sum_pos' (fun i _ => rows i)
      ⟨u, Finset.mem_univ _, Finset.sum_pos' (fun j _ => hn u j) ⟨u, Finset.mem_univ _,hp⟩⟩
  have form : ∀ i j, B i j =
      4*(n:ℝ)*(A i j*x i*x j) + 2*T*(x i)^2 + 2*T*(x j)^2 -
        (if j = i then 4*(n:ℝ)*T*(x i)^2 else 0) := by
    intro i j
    unfold B D
    by_cases h : i = j
    · subst j; simp; ring
    · simp only [h, Ne.symm h, ite_false]; ring
  have eq : (∑ i, ∑ j, B i j) = 4*(n:ℝ)*(∑ i, ∑ j, A i j*x i*x j) := by
    simp only [form, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [eq] at pos
  exact pos_of_mul_pos_right pos (by positivity)

def form (G V : Block) (i j : Fin V.length) : ℝ :=
  value (entry G V[i.val] V[j.val])

def Good (G V : Block) : Prop :=
  (∀ v ∈ V, v.length = G.length) ∧
  ∀ x : Fin V.length → ℝ, (∃ i, x i ≠ 0) →
    0 < ∑ i, ∑ j, form G V i j*x i*x j

theorem checkSound {G V : Block} (ok : check G V = true) : Good G V := by
  have mem (i : Fin V.length) : (V[i.val],i.val) ∈ V.zipIdx := by
    have h : i.val < V.zipIdx.length := by simpa using i.isLt
    simpa only [List.getElem_zipIdx, Nat.zero_add] using List.getElem_mem h
  have row (i : Fin V.length) : checkRow G V i.val V[i.val] = true :=
    List.all_eq_true.mp ok _ (mem i)
  constructor
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hv
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (row ⟨i,hi⟩)).1
  · apply positive (form G V)
    intro i j
    have h : close V.length i.val j.val (entry G V[i.val] V[j.val]) = true :=
      List.all_eq_true.mp (Bool.and_eq_true_iff.mp (row i)).2 _ (mem j)
    simpa only [form, Fin.val_inj] using envelope h

end
end EccentricPolya.Trial
#print axioms EccentricPolya.Trial.checkSound
