import EccentricPolyaDiskCount
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral
set_option maxHeartbeats 2600000
variable {u v : ℝ → ℝ} {l b x : ℝ} {n : ℕ}


theorem modeBound (m : ℕ) (xp : 0 ≤ x) (n : ℕ) (np : 0 < n)
    (le : x ≤ n) : modes m x ≤ n := by
  unfold modes
  apply csSup_le'
  intro i hi
  exact rankBound np (by linarith only [pow_le_pow_left₀ xp le 2,sq_nonneg (m:ℝ)])
    (show Space m x i from hi)

theorem boxCount (xp : 0 ≤ x) (n : ℕ) (np : 0 < n) (le : x ≤ n) :
    count x ≤ n + 2*n*n := by
  have s : ∑ j ∈ Finset.range ⌈x⌉₊, modes (j+1) x ≤ n*n := by
    calc
      _ ≤ ∑ _j ∈ Finset.range ⌈x⌉₊, n :=
        Finset.sum_le_sum (fun j _ => modeBound (j+1) xp n np le)
      _ = ⌈x⌉₊ * n := by simp
      _ ≤ n*n := Nat.mul_le_mul_right _ (Nat.ceil_le.mpr le)
  unfold count
  rw [mul_assoc]
  exact Nat.add_le_add (modeBound 0 xp n np le) (Nat.mul_le_mul_left 2 s)

/-- Explicit local control to absorb the bounded part of the inner
disk when the outer barrier is large. -/
theorem boxError (xp : 0 ≤ x) (n : ℕ) (np : 0 < n) (le : x ≤ n) :
    |error x| ≤ 4*((n:ℝ)+2*n*n) := by
  have a : (count x:ℝ) ≤ (n:ℝ)+2*n*n := by exact_mod_cast boxCount xp n np le
  unfold error
  rw [abs_le]
  constructor <;> linarith only [a,xp,le,pow_le_pow_left₀ xp le 2,sq_nonneg x,
    Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) (count x),sq_nonneg (n:ℝ)]

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.boxCount
#print axioms EccentricPolya.Disk.boxError
