import PolyaDegreeTwelveMoments
import EccentricPolyaFrontier

/-!
# Actual native eccentric Neumann index 7
The radius-dependent archived trial bases are instantiated in the exact
native integral compiler, then consumed by the already-proved min–max theorem.
-/
noncomputable section
set_option maxHeartbeats 160000000
set_option maxRecDepth 8192
open Set
namespace EccentricPolya.SobolevTransverse
open HighDimensionalNeumannPolya

private theorem switchedHole (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    EccentricPolya.Hole r d := by
  have h1 : r<1 := by linarith [abs_nonneg d]
  refine ⟨hr,h1,?_⟩
  rw [← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr (by linarith)

def sevenLowBasis : Fin 8 → List TrialTerm :=
  ![[⟨0,0,1⟩],[⟨1,0,1⟩],[⟨2,0,1⟩,⟨0,2,-1⟩],[⟨3,0,1⟩,⟨1,2,-3⟩],[⟨2,0,1⟩,⟨0,2,1⟩],[⟨0,1,1⟩],[⟨1,1,1⟩],[⟨2,1,3⟩,⟨0,3,-1⟩]]

def sevenLowArchive (r d : ℝ) : Fin 8 → Fin 8 → ℝ :=
  ![![Frontier.radS000 r d,Frontier.radS001 r d,Frontier.radS002 r d,Frontier.radS003 r d,Frontier.radS004 r d,0,0,0],
    ![Frontier.radS001 r d,Frontier.radS011 r d,Frontier.radS012 r d,Frontier.radS013 r d,Frontier.radS014 r d,0,0,0],
    ![Frontier.radS002 r d,Frontier.radS012 r d,Frontier.radS022 r d,Frontier.radS023 r d,Frontier.radS024 r d,0,0,0],
    ![Frontier.radS003 r d,Frontier.radS013 r d,Frontier.radS023 r d,Frontier.radS033 r d,Frontier.radS034 r d,0,0,0],
    ![Frontier.radS004 r d,Frontier.radS014 r d,Frontier.radS024 r d,Frontier.radS034 r d,Frontier.radS044 r d,0,0,0],
    ![0,0,0,0,0,Frontier.angS000 r d,Frontier.angS001 r d,Frontier.angS002 r d],
    ![0,0,0,0,0,Frontier.angS001 r d,Frontier.angS011 r d,Frontier.angS012 r d],
    ![0,0,0,0,0,Frontier.angS002 r d,Frontier.angS012 r d,Frontier.angS022 r d]]

private theorem sevenLowValid (i : Fin 8) : validTerms 6 (sevenLowBasis i) := by
  fin_cases i <;> simp [validTerms,sevenLowBasis]

theorem sevenLowEntries (d r : ℝ) (i j : Fin 8) :
    sparseBudget d r 7 (sevenLowBasis i) (sevenLowBasis j)=sevenLowArchive r d i j := by
  rw [sparseBudgetDegreeTwelve _ _ _ _ _ (sevenLowValid i) (sevenLowValid j)]
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [degreeTwelveBudget,degreeTwelveTerms,termsMul,termMul,termsPartial,termPartial,
      sevenLowBasis,sevenLowArchive,Fin.sum_univ_two,degreeTwelveMoment,degreeTenMoment,
      Frontier.radS000,Frontier.radS001,Frontier.radS002,Frontier.radS003,Frontier.radS004,Frontier.radS011,Frontier.radS012,Frontier.radS013,Frontier.radS014,Frontier.radS022,Frontier.radS023,Frontier.radS024,Frontier.radS033,Frontier.radS034,Frontier.radS044,Frontier.angS000,Frontier.angS001,Frontier.angS002,Frontier.angS011,Frontier.angS012,Frontier.angS022]
  all_goals ring


def sevenHighBasis : Fin 8 → List TrialTerm :=
  ![[⟨0,0,1⟩],[⟨1,0,1⟩],[⟨2,0,1⟩,⟨0,2,-1⟩],[⟨3,0,1⟩,⟨1,2,-3⟩],[⟨0,1,1⟩],[⟨1,1,1⟩],[⟨2,1,3⟩,⟨0,3,-1⟩],[⟨3,1,6⟩,⟨1,3,-6⟩,⟨5,1,-4⟩,⟨1,5,4⟩]]

def sevenHighArchive (r d : ℝ) : Fin 8 → Fin 8 → ℝ :=
  ![![Frontier.radS000 r d,Frontier.radS001 r d,Frontier.radS002 r d,Frontier.radS003 r d,0,0,0,0],
    ![Frontier.radS001 r d,Frontier.radS011 r d,Frontier.radS012 r d,Frontier.radS013 r d,0,0,0,0],
    ![Frontier.radS002 r d,Frontier.radS012 r d,Frontier.radS022 r d,Frontier.radS023 r d,0,0,0,0],
    ![Frontier.radS003 r d,Frontier.radS013 r d,Frontier.radS023 r d,Frontier.radS033 r d,0,0,0,0],
    ![0,0,0,0,Frontier.angS000 r d,Frontier.angS001 r d,Frontier.angS002 r d,Frontier.angS003 r d],
    ![0,0,0,0,Frontier.angS001 r d,Frontier.angS011 r d,Frontier.angS012 r d,Frontier.angS013 r d],
    ![0,0,0,0,Frontier.angS002 r d,Frontier.angS012 r d,Frontier.angS022 r d,Frontier.angS023 r d],
    ![0,0,0,0,Frontier.angS003 r d,Frontier.angS013 r d,Frontier.angS023 r d,Frontier.angS033 r d]]

private theorem sevenHighValid (i : Fin 8) : validTerms 6 (sevenHighBasis i) := by
  fin_cases i <;> simp [validTerms,sevenHighBasis]

theorem sevenHighEntries (d r : ℝ) (i j : Fin 8) :
    sparseBudget d r 7 (sevenHighBasis i) (sevenHighBasis j)=sevenHighArchive r d i j := by
  rw [sparseBudgetDegreeTwelve _ _ _ _ _ (sevenHighValid i) (sevenHighValid j)]
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [degreeTwelveBudget,degreeTwelveTerms,termsMul,termMul,termsPartial,termPartial,
      sevenHighBasis,sevenHighArchive,Fin.sum_univ_two,degreeTwelveMoment,degreeTenMoment,
      Frontier.radS000,Frontier.radS001,Frontier.radS002,Frontier.radS003,Frontier.radS011,Frontier.radS012,Frontier.radS013,Frontier.radS022,Frontier.radS023,Frontier.radS033,Frontier.angS000,Frontier.angS001,Frontier.angS002,Frontier.angS003,Frontier.angS011,Frontier.angS012,Frontier.angS013,Frontier.angS022,Frontier.angS023,Frontier.angS033]
  all_goals ring


private theorem sevenLowPos (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1)
    (hs : 4*r≤1)
    (a : Fin 8 → ℝ) (ha : a≠0) :
    0<∑ i, ∑ j, a i*a j*sevenLowArchive r d i j := by
  have hn : (a 0≠0 ∨ a 1≠0 ∨ a 2≠0 ∨ a 3≠0 ∨ a 4≠0) ∨ (a 5≠0 ∨ a 6≠0 ∨ a 7≠0) := by
    by_contra! hh
    apply ha
    funext i
    fin_cases i
    · exact hh.1.1
    · exact hh.1.2.1
    · exact hh.1.2.2.1
    · exact hh.1.2.2.2.1
    · exact hh.1.2.2.2.2
    · exact hh.2.1
    · exact hh.2.2.1
    · exact hh.2.2.2
  have hn' : (a 0≠0 ∨ a 1≠0 ∨ a 2≠0 ∨ a 3≠0 ∨ a 4≠0) ∨ (a 5≠0 ∨ a 6≠0 ∨ a 7≠0 ∨ (0:ℝ)≠0) := by simpa using hn
  have he : (∑ i,∑ j,a i*a j*sevenLowArchive r d i j) =
      Frontier.radS0 r d (a 0) (a 1) (a 2) (a 3) (a 4) + Frontier.angS0 r d (a 5) (a 6) (a 7) 0 := by
    simp [Fin.sum_univ_succ,sevenLowArchive,Frontier.radS0,Frontier.angS0]
    ring
  rw [he]
  exact Frontier.switchSeven (switchedHole d r hr hfit) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) 0
    (Or.inl ⟨hs,rfl⟩) hn'


private theorem sevenHighPos (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1)
    (hs : 1≤4*r)
    (a : Fin 8 → ℝ) (ha : a≠0) :
    0<∑ i, ∑ j, a i*a j*sevenHighArchive r d i j := by
  have hn : (a 0≠0 ∨ a 1≠0 ∨ a 2≠0 ∨ a 3≠0) ∨ (a 4≠0 ∨ a 5≠0 ∨ a 6≠0 ∨ a 7≠0) := by
    by_contra! hh
    apply ha
    funext i
    fin_cases i
    · exact hh.1.1
    · exact hh.1.2.1
    · exact hh.1.2.2.1
    · exact hh.1.2.2.2
    · exact hh.2.1
    · exact hh.2.2.1
    · exact hh.2.2.2.1
    · exact hh.2.2.2.2
  have hn' : (a 0≠0 ∨ a 1≠0 ∨ a 2≠0 ∨ a 3≠0 ∨ (0:ℝ)≠0) ∨ (a 4≠0 ∨ a 5≠0 ∨ a 6≠0 ∨ a 7≠0) := by simpa using hn
  have he : (∑ i,∑ j,a i*a j*sevenHighArchive r d i j) =
      Frontier.radS0 r d (a 0) (a 1) (a 2) (a 3) 0 + Frontier.angS0 r d (a 4) (a 5) (a 6) (a 7) := by
    simp [Fin.sum_univ_succ,sevenHighArchive,Frontier.radS0,Frontier.angS0]
    ring
  rw [he]
  exact Frontier.switchSeven (switchedHole d r hr hfit) (a 0) (a 1) (a 2) (a 3) 0 (a 4) (a 5) (a 6) (a 7)
    (Or.inr ⟨hs,rfl⟩) hn'


/-- Actual native index 7 on every strictly separated eccentric geometry. -/
theorem actualSeventhEigenvalue (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    (1-r^2)*(admissibleDomain d r hr hfit).mu 7 < 28 := by
  by_cases hs : 4*r≤1
  · have h := sparseBudgetEigenvalue d r hr hfit 7 (by decide) sevenLowBasis
      (sevenLowArchive r d) (sevenLowEntries d r) (sevenLowPos d r hr hfit hs)
    norm_num at h
    exact h
  · have h := sparseBudgetEigenvalue d r hr hfit 7 (by decide) sevenHighBasis
      (sevenHighArchive r d) (sevenHighEntries d r) (sevenHighPos d r hr hfit (le_of_not_ge hs))
    norm_num at h
    exact h

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.sevenLowEntries
#print axioms EccentricPolya.SobolevTransverse.sevenHighEntries
#print axioms EccentricPolya.SobolevTransverse.actualSeventhEigenvalue
