import EccentricPolyaLogMode
noncomputable section
namespace EccentricPolya.Disk
open Real Set MeasureTheory intervalIntegral Shoot Filter Topology
set_option maxHeartbeats 3200000
variable {m n : ℕ} {x a b : ℝ}


/-- The angular sum in action coordinates, with the zero sector once. -/
theorem totalLength (xp : 0 < x) :
    let S := ∑ i : Sectors x, actionLength x (order x i)
    π*x^2/4-x ≤ S ∧ S ≤ π*x^2/4+x := by
  let F t := ∑ i : Sectors x, speed x (order x i) t
  let A (t : ℝ) := π*x^2/2*t
  have ca : Continuous A := by unfold A; fun_prop
  have ia := ca.intervalIntegrable 0 1 (μ:=volume)
  have jf : IntervalIntegrable F volume 0 1 :=
    sumInt Finset.univ (fun i _ => speedInt xp.le (order x i))
  have e : (∫ t in (0:ℝ)..1, F t) = ∑ i : Sectors x, actionLength x (order x i) := by
    unfold F actionLength
    exact intervalIntegral.integral_finsetSum (fun i _ => speedInt xp.le (order x i))
  have bounds t (ht : t ∈ Ioo (0:ℝ) 1) : A t - x ≤ F t ∧ F t ≤ A t + x := by
    obtain ⟨l,r⟩ := arcSum (mul_pos ht.1 xp) (mul_le_of_le_one_left xp.le ht.2.le)
    unfold F speed A
    rw [← Finset.sum_div,le_div_iff₀ ht.1,div_le_iff₀ ht.1]
    constructor <;> linarith only [l,r]
  have l := integral_mono_on_of_le_Ioo zero_le_one
    (ia.sub (intervalIntegrable_const (c:=x))) jf (fun t ht => (bounds t ht).1)
  have r := integral_mono_on_of_le_Ioo zero_le_one
    jf (ia.add (intervalIntegrable_const (c:=x))) (fun t ht => (bounds t ht).2)
  have j : (∫ t in (0:ℝ)..1, A t) = π*x^2/4 := by
    unfold A; rw [intervalIntegral.integral_const_mul,integral_id]; ring
  rw [e,intervalIntegral.integral_sub ia intervalIntegrable_const,j,
    intervalIntegral.integral_const,smul_eq_mul] at l
  rw [e,intervalIntegral.integral_add ia intervalIntegrable_const,j,
    intervalIntegral.integral_const,smul_eq_mul] at r
  dsimp only
  constructor <;> linarith only [l,r]

theorem lengthGap (xp : 1 ≤ x) :
    let S := ∑ i : Sectors x, actionLength x (order x i)
    S - (1+2*(⌈x⌉₊:ℝ))*(π+2) ≤ (count x:ℝ)*π ∧
      (count x:ℝ)*π ≤ S + (2+2*(⌈x⌉₊:ℝ))*π := by
  have p : 0 < x := by linarith
  have l := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Sectors x) _ => modeLower p (order x i))
  simp only [← Finset.sum_mul,Finset.sum_add_distrib,← Nat.cast_sum,sumModes,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one] at l
  have card : (Fintype.card (Sectors x):ℝ) = 1+2*(⌈x⌉₊:ℝ) := by
    simp [Sectors]
  rw [card] at l
  dsimp only
  refine ⟨by linarith only [l],?_⟩
  have r := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Fin 2 × Fin ⌈x⌉₊) _ =>
    modeUpper p (Nat.succ_pos i.2.val))
  rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat] at r
  rw [← sumModes,Fintype.sum_sum_type,Fintype.sum_sum_type,Nat.cast_add,Nat.cast_sum]
  simp only [order,Finset.sum_const,Finset.card_univ,Fintype.card_unit,one_smul]
  rw [Nat.cast_sum]
  simp only [Nat.succ_eq_add_one] at r
  linarith only [r,zeroUpper xp]

theorem linearWeyl (xp : 1 ≤ x) :
    x^2-18*x-24 ≤ 4*(count x:ℝ) ∧ 4*(count x:ℝ) ≤ x^2+10*x+16 := by
  have p : 0 < x := by linarith
  obtain ⟨l,r⟩ := totalLength p
  obtain ⟨u,v⟩ := lengthGap xp
  have c := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one p.le).le pi_pos.le
  have j := mul_le_mul_of_nonneg_right two_le_pi p.le
  have z := Nat.ceil_lt_add_one p.le
  constructor <;> apply le_of_mul_le_mul_right _ pi_pos <;> linarith only [l,r,u,v,c,j,z,two_le_pi]

theorem boundaryScale (xp : 1 ≤ x) : |error x| ≤ 20*x+24 := by
  obtain ⟨l,r⟩ := linearWeyl xp
  unfold error
  rw [abs_le]
  constructor <;> linarith only [l,r,xp]

end EccentricPolya.Disk
#print axioms EccentricPolya.Disk.lengthGap
#print axioms EccentricPolya.Disk.linearWeyl
#print axioms EccentricPolya.Disk.boundaryScale
