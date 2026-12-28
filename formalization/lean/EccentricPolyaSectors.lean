import EccentricPolyaSigns
import Mathlib.Tactic.FieldSimp
namespace EccentricPolya.Miller

/-- z counts positive ordinary roots, d positive derivative roots.
Keep sectors separate even when two sectors have the same frequency. -/
def sectors (z d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1 + z 1
  | i+1 => sectors z d i + 2*d (i+1)

noncomputable def flip (W : ℕ → ℝ) (j : ℕ) :=
  if decide (0 < W j) = decide (0 < W (j+1)) then 0 else 1

noncomputable def extra (p : ℕ) (W : ℕ → ℝ) (j : ℕ) :=
  if decide (0 < W j) = decide (0 < slope p j (W j) (W (j+1))) then 0 else 1

theorem sectorSum {p n : ℕ} {W : ℕ → ℝ} {z d : ℕ → ℕ}
    (interlace : ∀ j, 1 ≤ j → j ≤ n →
      z j = z (j+1) + flip W j ∧ d j = z j + extra p W j) :
    sectors z d n = tally p W n + (2*n+1)*z (n+1) := by
  induction n with
  | zero => simp [sectors, tally]
  | succ i ih =>
    obtain ⟨a,b⟩ := interlace (i+1) (by omega) le_rfl
    rw [sectors, ih (fun j l u => interlace j l (by omega)), b, a, tally]
    have ident (j : ℕ) : bonus j (word (W j) (slope p j (W j) (W (j+1)))) (decide (0 < W (j+1))) =
        (2*j+1)*flip W j + 2*extra p W j := by
      by_cases v : 0 < W j <;> by_cases w : 0 < W (j+1) <;>
        by_cases s : 0 < slope p j (W j) (W (j+1)) <;> simp [bonus,word,flip,extra,v,w,s]
    rw [ident]
    ring

/-- Replace DiskLaw's cone and global count by local interlacing and the
two top inequalities. The spectrum and local Bessel facts are still inputs. -/
theorem ofSectors {F : ℕ → ℕ}
    (localData : ∀ p n : ℕ, 0 < p → 0 < n → 4*p < q*(n+1)*(n+1) →
      ∃ W : ℕ → ℝ, Rec p W n ∧
        (q:ℝ)*(n+1)*W (n+1) < 2*W n ∧ W n < (q:ℝ)*(n+1)*W (n+1) ∧
        (Clear p W n → ∃ z d, F p = sectors z d n ∧ z (n+1) = 0 ∧
          ∀ j, 1 ≤ j → j ≤ n → z j = z (j+1) + flip W j ∧ d j = z j + extra p W j)) :
    DiskLaw F := by
  intro p n hp hn top
  obtain ⟨W,recW,l,u,h⟩ := localData p n hp hn top
  let Q : ℝ := (q:ℝ)*(n+1)
  have hq : 0 < Q := by unfold Q q; positivity
  refine ⟨W,(Q*W (n+1)-W n)/Q,(2*W n-Q*W (n+1))/(2*Q),
    div_pos (sub_pos.mpr u) hq,div_pos (sub_pos.mpr l) (mul_pos two_pos hq),recW,?_,?_,?_⟩
  · simp only [cur,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_zero,sub_zero]
    have qp : 0 < (q:ℝ) := by unfold q; norm_num
    unfold Q at *
    field_simp
    ring
  · field_simp
    ring
  · intro clear
    obtain ⟨z,d,e,tail,law⟩ := h clear
    rw [e, sectorSum law,tail,mul_zero,add_zero]

end EccentricPolya.Miller
#print axioms EccentricPolya.Miller.ofSectors
