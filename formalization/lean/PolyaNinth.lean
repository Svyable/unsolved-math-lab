import PolyaDegreeFourteenMoments
import EccentricPolyaNine

/-!
# Actual native eccentric Neumann index nine
The odd fifth direction switches at r=2/5. Both physical finite
bases have their budget checked against the archived positivity form.
-/
noncomputable section
set_option maxHeartbeats 220000000
set_option maxRecDepth 8192
open Set
namespace EccentricPolya.SobolevTransverse
open HighDimensionalNeumannPolya

private theorem ninthHole (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    EccentricPolya.Hole r d := by
  have h1 : r<1 := by linarith [abs_nonneg d]
  refine ⟨hr,h1,?_⟩
  rw [← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr (by linarith)

def nineLowBasis : Fin 10 → List TrialTerm :=
  ![[⟨0,0,1⟩],[⟨1,0,1⟩],[⟨2,0,1⟩,⟨0,2,-1⟩],[⟨3,0,1⟩,⟨1,2,-3⟩],[⟨4,0,3⟩,⟨2,2,-18⟩,⟨0,4,3⟩,⟨6,0,-2⟩,⟨4,2,10⟩,⟨2,4,10⟩,⟨0,6,-2⟩],[⟨0,1,1⟩],[⟨1,1,1⟩],[⟨2,1,3⟩,⟨0,3,-1⟩],[⟨3,1,6⟩,⟨1,3,-6⟩,⟨5,1,-4⟩,⟨1,5,4⟩],[⟨2,1,2⟩,⟨0,3,2⟩,⟨4,1,-1⟩,⟨2,3,-2⟩,⟨0,5,-1⟩]]

def nineLowArchive (r d : ℝ) : Fin 10 → Fin 10 → ℝ :=
  ![![(Nine.commonS000 r d)/14,(Nine.commonS001 r d)/14,(Nine.commonS002 r d)/14,(Nine.commonS003 r d)/14,(Nine.commonS004 r d)/14,0,0,0,0,0],
    ![(Nine.commonS001 r d)/14,(Nine.commonS011 r d)/14,(Nine.commonS012 r d)/14,(Nine.commonS013 r d)/14,(Nine.commonS014 r d)/14,0,0,0,0,0],
    ![(Nine.commonS002 r d)/14,(Nine.commonS012 r d)/14,(Nine.commonS022 r d)/14,(Nine.commonS023 r d)/14,(Nine.commonS024 r d)/14,0,0,0,0,0],
    ![(Nine.commonS003 r d)/14,(Nine.commonS013 r d)/14,(Nine.commonS023 r d)/14,(Nine.commonS033 r d)/14,(Nine.commonS034 r d)/14,0,0,0,0,0],
    ![(Nine.commonS004 r d)/14,(Nine.commonS014 r d)/14,(Nine.commonS024 r d)/14,(Nine.commonS034 r d)/14,(Nine.commonS044 r d)/14,0,0,0,0,0],
    ![0,0,0,0,0,(Nine.lowS000 r d)/14,(Nine.lowS001 r d)/14,(Nine.lowS002 r d)/14,(Nine.lowS003 r d)/14,(Nine.lowS004 r d)/14],
    ![0,0,0,0,0,(Nine.lowS001 r d)/14,(Nine.lowS011 r d)/14,(Nine.lowS012 r d)/14,(Nine.lowS013 r d)/14,(Nine.lowS014 r d)/14],
    ![0,0,0,0,0,(Nine.lowS002 r d)/14,(Nine.lowS012 r d)/14,(Nine.lowS022 r d)/14,(Nine.lowS023 r d)/14,(Nine.lowS024 r d)/14],
    ![0,0,0,0,0,(Nine.lowS003 r d)/14,(Nine.lowS013 r d)/14,(Nine.lowS023 r d)/14,(Nine.lowS033 r d)/14,(Nine.lowS034 r d)/14],
    ![0,0,0,0,0,(Nine.lowS004 r d)/14,(Nine.lowS014 r d)/14,(Nine.lowS024 r d)/14,(Nine.lowS034 r d)/14,(Nine.lowS044 r d)/14]]

private theorem nineLowValid (i : Fin 10) : validTerms 7 (nineLowBasis i) := by
  fin_cases i <;> simp [validTerms,nineLowBasis]

theorem nineLowEntries (d r : ℝ) (i j : Fin 10) :
    sparseBudget d r 9 (nineLowBasis i) (nineLowBasis j)=nineLowArchive r d i j := by
  rw [sparseBudgetDegreeFourteen _ _ _ _ _ (nineLowValid i) (nineLowValid j)]
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [degreeFourteenBudget,degreeFourteenTerms,termsMul,termMul,termsPartial,termPartial,
      nineLowBasis,nineLowArchive,Fin.sum_univ_two,degreeFourteenMoment,degreeTwelveMoment,degreeTenMoment,
      Nine.commonS000,Nine.commonS001,Nine.commonS002,Nine.commonS003,Nine.commonS004,Nine.commonS011,Nine.commonS012,Nine.commonS013,Nine.commonS014,Nine.commonS022,Nine.commonS023,Nine.commonS024,Nine.commonS033,Nine.commonS034,Nine.commonS044,Nine.lowS000,Nine.lowS001,Nine.lowS002,Nine.lowS003,Nine.lowS004,Nine.lowS011,Nine.lowS012,Nine.lowS013,Nine.lowS014,Nine.lowS022,Nine.lowS023,Nine.lowS024,Nine.lowS033,Nine.lowS034,Nine.lowS044]
  all_goals ring


def nineHighBasis : Fin 10 → List TrialTerm :=
  ![[⟨0,0,1⟩],[⟨1,0,1⟩],[⟨2,0,1⟩,⟨0,2,-1⟩],[⟨3,0,1⟩,⟨1,2,-3⟩],[⟨4,0,3⟩,⟨2,2,-18⟩,⟨0,4,3⟩,⟨6,0,-2⟩,⟨4,2,10⟩,⟨2,4,10⟩,⟨0,6,-2⟩],[⟨0,1,1⟩],[⟨1,1,1⟩],[⟨2,1,3⟩,⟨0,3,-1⟩],[⟨3,1,6⟩,⟨1,3,-6⟩,⟨5,1,-4⟩,⟨1,5,4⟩],[⟨4,1,20⟩,⟨2,3,-40⟩,⟨0,5,4⟩,⟨6,1,-15⟩,⟨4,3,15⟩,⟨2,5,27⟩,⟨0,7,-3⟩]]

def nineHighArchive (r d : ℝ) : Fin 10 → Fin 10 → ℝ :=
  ![![(Nine.commonS000 r d)/14,(Nine.commonS001 r d)/14,(Nine.commonS002 r d)/14,(Nine.commonS003 r d)/14,(Nine.commonS004 r d)/14,0,0,0,0,0],
    ![(Nine.commonS001 r d)/14,(Nine.commonS011 r d)/14,(Nine.commonS012 r d)/14,(Nine.commonS013 r d)/14,(Nine.commonS014 r d)/14,0,0,0,0,0],
    ![(Nine.commonS002 r d)/14,(Nine.commonS012 r d)/14,(Nine.commonS022 r d)/14,(Nine.commonS023 r d)/14,(Nine.commonS024 r d)/14,0,0,0,0,0],
    ![(Nine.commonS003 r d)/14,(Nine.commonS013 r d)/14,(Nine.commonS023 r d)/14,(Nine.commonS033 r d)/14,(Nine.commonS034 r d)/14,0,0,0,0,0],
    ![(Nine.commonS004 r d)/14,(Nine.commonS014 r d)/14,(Nine.commonS024 r d)/14,(Nine.commonS034 r d)/14,(Nine.commonS044 r d)/14,0,0,0,0,0],
    ![0,0,0,0,0,(Nine.highS000 r d)/14,(Nine.highS001 r d)/14,(Nine.highS002 r d)/14,(Nine.highS003 r d)/14,(Nine.highS004 r d)/14],
    ![0,0,0,0,0,(Nine.highS001 r d)/14,(Nine.highS011 r d)/14,(Nine.highS012 r d)/14,(Nine.highS013 r d)/14,(Nine.highS014 r d)/14],
    ![0,0,0,0,0,(Nine.highS002 r d)/14,(Nine.highS012 r d)/14,(Nine.highS022 r d)/14,(Nine.highS023 r d)/14,(Nine.highS024 r d)/14],
    ![0,0,0,0,0,(Nine.highS003 r d)/14,(Nine.highS013 r d)/14,(Nine.highS023 r d)/14,(Nine.highS033 r d)/14,(Nine.highS034 r d)/14],
    ![0,0,0,0,0,(Nine.highS004 r d)/14,(Nine.highS014 r d)/14,(Nine.highS024 r d)/14,(Nine.highS034 r d)/14,(Nine.highS044 r d)/14]]

private theorem nineHighValid (i : Fin 10) : validTerms 7 (nineHighBasis i) := by
  fin_cases i <;> simp [validTerms,nineHighBasis]

theorem nineHighEntries (d r : ℝ) (i j : Fin 10) :
    sparseBudget d r 9 (nineHighBasis i) (nineHighBasis j)=nineHighArchive r d i j := by
  rw [sparseBudgetDegreeFourteen _ _ _ _ _ (nineHighValid i) (nineHighValid j)]
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [degreeFourteenBudget,degreeFourteenTerms,termsMul,termMul,termsPartial,termPartial,
      nineHighBasis,nineHighArchive,Fin.sum_univ_two,degreeFourteenMoment,degreeTwelveMoment,degreeTenMoment,
      Nine.commonS000,Nine.commonS001,Nine.commonS002,Nine.commonS003,Nine.commonS004,Nine.commonS011,Nine.commonS012,Nine.commonS013,Nine.commonS014,Nine.commonS022,Nine.commonS023,Nine.commonS024,Nine.commonS033,Nine.commonS034,Nine.commonS044,Nine.highS000,Nine.highS001,Nine.highS002,Nine.highS003,Nine.highS004,Nine.highS011,Nine.highS012,Nine.highS013,Nine.highS014,Nine.highS022,Nine.highS023,Nine.highS024,Nine.highS033,Nine.highS034,Nine.highS044]
  all_goals ring


private theorem nineLowPos (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1)
    (hs : 5*r≤2)
    (a : Fin 10 → ℝ) (ha : a≠0) :
    0<∑ i, ∑ j, a i*a j*nineLowArchive r d i j := by
  have hn : (a 5≠0 ∨ a 6≠0 ∨ a 7≠0 ∨ a 8≠0 ∨ a 9≠0) ∨
      (a 0≠0 ∨ a 1≠0 ∨ a 2≠0 ∨ a 3≠0 ∨ a 4≠0) := by
    by_contra! hh
    apply ha
    funext i
    fin_cases i
    · exact hh.2.1
    · exact hh.2.2.1
    · exact hh.2.2.2.1
    · exact hh.2.2.2.2.1
    · exact hh.2.2.2.2.2
    · exact hh.1.1
    · exact hh.1.2.1
    · exact hh.1.2.2.1
    · exact hh.1.2.2.2.1
    · exact hh.1.2.2.2.2
  have he : (∑ i,∑ j,a i*a j*nineLowArchive r d i j) =
      (Nine.lowS0 r d (a 5) (a 6) (a 7) (a 8) (a 9) +
        Nine.commonS0 r d (a 0) (a 1) (a 2) (a 3) (a 4))/14 := by
    simp [Fin.sum_univ_succ,nineLowArchive,Nine.lowS0,Nine.commonS0]
    ring
  have hh := Nine.switchNine (ninthHole d r hr hfit)
    (a 5) (a 6) (a 7) (a 8) (a 9) (a 0) (a 1) (a 2) (a 3) (a 4) hn
  simp [Nine.oddForm,hs] at hh
  rw [he]
  exact div_pos hh (by norm_num)


private theorem nineHighPos (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1)
    (hs : ¬5*r≤2)
    (a : Fin 10 → ℝ) (ha : a≠0) :
    0<∑ i, ∑ j, a i*a j*nineHighArchive r d i j := by
  have hn : (a 5≠0 ∨ a 6≠0 ∨ a 7≠0 ∨ a 8≠0 ∨ a 9≠0) ∨
      (a 0≠0 ∨ a 1≠0 ∨ a 2≠0 ∨ a 3≠0 ∨ a 4≠0) := by
    by_contra! hh
    apply ha
    funext i
    fin_cases i
    · exact hh.2.1
    · exact hh.2.2.1
    · exact hh.2.2.2.1
    · exact hh.2.2.2.2.1
    · exact hh.2.2.2.2.2
    · exact hh.1.1
    · exact hh.1.2.1
    · exact hh.1.2.2.1
    · exact hh.1.2.2.2.1
    · exact hh.1.2.2.2.2
  have he : (∑ i,∑ j,a i*a j*nineHighArchive r d i j) =
      (Nine.highS0 r d (a 5) (a 6) (a 7) (a 8) (a 9) +
        Nine.commonS0 r d (a 0) (a 1) (a 2) (a 3) (a 4))/14 := by
    simp [Fin.sum_univ_succ,nineHighArchive,Nine.highS0,Nine.commonS0]
    ring
  have hh := Nine.switchNine (ninthHole d r hr hfit)
    (a 5) (a 6) (a 7) (a 8) (a 9) (a 0) (a 1) (a 2) (a 3) (a 4) hn
  simp [Nine.oddForm,hs] at hh
  rw [he]
  exact div_pos hh (by norm_num)


/-- Actual native index nine, every strictly separated eccentric geometry. -/
theorem actualNinthEigenvalue (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    (1-r^2)*(admissibleDomain d r hr hfit).mu 9 < 36 := by
  by_cases hs : 5*r≤2
  · have h := sparseBudgetEigenvalue d r hr hfit 9 (by decide) nineLowBasis
      (nineLowArchive r d) (nineLowEntries d r) (nineLowPos d r hr hfit hs)
    norm_num at h
    exact h
  · have h := sparseBudgetEigenvalue d r hr hfit 9 (by decide) nineHighBasis
      (nineHighArchive r d) (nineHighEntries d r) (nineHighPos d r hr hfit hs)
    norm_num at h
    exact h

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.nineLowEntries
#print axioms EccentricPolya.SobolevTransverse.nineHighEntries
#print axioms EccentricPolya.SobolevTransverse.actualNinthEigenvalue
