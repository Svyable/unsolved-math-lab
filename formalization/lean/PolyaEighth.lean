import PolyaDegreeTwelveMoments
import EccentricPolyaEight

/-!
# Actual native eccentric Neumann index 8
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

def eightLowBasis : Fin 9 → List TrialTerm :=
  ![[⟨0,0,1⟩],[⟨1,0,1⟩],[⟨2,0,1⟩,⟨0,2,-1⟩],[⟨3,0,1⟩,⟨1,2,-3⟩],[⟨2,0,1⟩,⟨0,2,1⟩],[⟨0,1,1⟩],[⟨1,1,1⟩],[⟨2,1,3⟩,⟨0,3,-1⟩],[⟨3,1,6⟩,⟨1,3,-6⟩,⟨5,1,-4⟩,⟨1,5,4⟩]]

def eightLowArchive (r d : ℝ) : Fin 9 → Fin 9 → ℝ :=
  ![![(Eight.lowS000 r d)/7,(Eight.lowS001 r d)/7,(Eight.lowS002 r d)/7,(Eight.lowS003 r d)/7,(Eight.lowS004 r d)/7,0,0,0,0],
    ![(Eight.lowS001 r d)/7,(Eight.lowS011 r d)/7,(Eight.lowS012 r d)/7,(Eight.lowS013 r d)/7,(Eight.lowS014 r d)/7,0,0,0,0],
    ![(Eight.lowS002 r d)/7,(Eight.lowS012 r d)/7,(Eight.lowS022 r d)/7,(Eight.lowS023 r d)/7,(Eight.lowS024 r d)/7,0,0,0,0],
    ![(Eight.lowS003 r d)/7,(Eight.lowS013 r d)/7,(Eight.lowS023 r d)/7,(Eight.lowS033 r d)/7,(Eight.lowS034 r d)/7,0,0,0,0],
    ![(Eight.lowS004 r d)/7,(Eight.lowS014 r d)/7,(Eight.lowS024 r d)/7,(Eight.lowS034 r d)/7,(Eight.lowS044 r d)/7,0,0,0,0],
    ![0,0,0,0,0,(Eight.oddS000 r d)/7,(Eight.oddS001 r d)/7,(Eight.oddS002 r d)/7,(Eight.oddS003 r d)/7],
    ![0,0,0,0,0,(Eight.oddS001 r d)/7,(Eight.oddS011 r d)/7,(Eight.oddS012 r d)/7,(Eight.oddS013 r d)/7],
    ![0,0,0,0,0,(Eight.oddS002 r d)/7,(Eight.oddS012 r d)/7,(Eight.oddS022 r d)/7,(Eight.oddS023 r d)/7],
    ![0,0,0,0,0,(Eight.oddS003 r d)/7,(Eight.oddS013 r d)/7,(Eight.oddS023 r d)/7,(Eight.oddS033 r d)/7]]

private theorem eightLowValid (i : Fin 9) : validTerms 6 (eightLowBasis i) := by
  fin_cases i <;> simp [validTerms,eightLowBasis]

theorem eightLowEntries (d r : ℝ) (i j : Fin 9) :
    sparseBudget d r 8 (eightLowBasis i) (eightLowBasis j)=eightLowArchive r d i j := by
  rw [sparseBudgetDegreeTwelve _ _ _ _ _ (eightLowValid i) (eightLowValid j)]
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [degreeTwelveBudget,degreeTwelveTerms,termsMul,termMul,termsPartial,termPartial,
      eightLowBasis,eightLowArchive,Fin.sum_univ_two,degreeTwelveMoment,degreeTenMoment,
      Eight.lowS000,Eight.lowS001,Eight.lowS002,Eight.lowS003,Eight.lowS004,Eight.lowS011,Eight.lowS012,Eight.lowS013,Eight.lowS014,Eight.lowS022,Eight.lowS023,Eight.lowS024,Eight.lowS033,Eight.lowS034,Eight.lowS044,Eight.oddS000,Eight.oddS001,Eight.oddS002,Eight.oddS003,Eight.oddS011,Eight.oddS012,Eight.oddS013,Eight.oddS022,Eight.oddS023,Eight.oddS033]
  all_goals ring


def eightHighBasis : Fin 9 → List TrialTerm :=
  ![[⟨0,0,1⟩],[⟨1,0,1⟩],[⟨2,0,1⟩,⟨0,2,-1⟩],[⟨3,0,1⟩,⟨1,2,-3⟩],[⟨4,0,3⟩,⟨2,2,-18⟩,⟨0,4,3⟩,⟨6,0,-2⟩,⟨4,2,10⟩,⟨2,4,10⟩,⟨0,6,-2⟩],[⟨0,1,1⟩],[⟨1,1,1⟩],[⟨2,1,3⟩,⟨0,3,-1⟩],[⟨3,1,6⟩,⟨1,3,-6⟩,⟨5,1,-4⟩,⟨1,5,4⟩]]

def eightHighArchive (r d : ℝ) : Fin 9 → Fin 9 → ℝ :=
  ![![(Eight.highS000 r d)/7,(Eight.highS001 r d)/7,(Eight.highS002 r d)/7,(Eight.highS003 r d)/7,(Eight.highS004 r d)/7,0,0,0,0],
    ![(Eight.highS001 r d)/7,(Eight.highS011 r d)/7,(Eight.highS012 r d)/7,(Eight.highS013 r d)/7,(Eight.highS014 r d)/7,0,0,0,0],
    ![(Eight.highS002 r d)/7,(Eight.highS012 r d)/7,(Eight.highS022 r d)/7,(Eight.highS023 r d)/7,(Eight.highS024 r d)/7,0,0,0,0],
    ![(Eight.highS003 r d)/7,(Eight.highS013 r d)/7,(Eight.highS023 r d)/7,(Eight.highS033 r d)/7,(Eight.highS034 r d)/7,0,0,0,0],
    ![(Eight.highS004 r d)/7,(Eight.highS014 r d)/7,(Eight.highS024 r d)/7,(Eight.highS034 r d)/7,(Eight.highS044 r d)/7,0,0,0,0],
    ![0,0,0,0,0,(Eight.oddS000 r d)/7,(Eight.oddS001 r d)/7,(Eight.oddS002 r d)/7,(Eight.oddS003 r d)/7],
    ![0,0,0,0,0,(Eight.oddS001 r d)/7,(Eight.oddS011 r d)/7,(Eight.oddS012 r d)/7,(Eight.oddS013 r d)/7],
    ![0,0,0,0,0,(Eight.oddS002 r d)/7,(Eight.oddS012 r d)/7,(Eight.oddS022 r d)/7,(Eight.oddS023 r d)/7],
    ![0,0,0,0,0,(Eight.oddS003 r d)/7,(Eight.oddS013 r d)/7,(Eight.oddS023 r d)/7,(Eight.oddS033 r d)/7]]

private theorem eightHighValid (i : Fin 9) : validTerms 6 (eightHighBasis i) := by
  fin_cases i <;> simp [validTerms,eightHighBasis]

theorem eightHighEntries (d r : ℝ) (i j : Fin 9) :
    sparseBudget d r 8 (eightHighBasis i) (eightHighBasis j)=eightHighArchive r d i j := by
  rw [sparseBudgetDegreeTwelve _ _ _ _ _ (eightHighValid i) (eightHighValid j)]
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [degreeTwelveBudget,degreeTwelveTerms,termsMul,termMul,termsPartial,termPartial,
      eightHighBasis,eightHighArchive,Fin.sum_univ_two,degreeTwelveMoment,degreeTenMoment,
      Eight.highS000,Eight.highS001,Eight.highS002,Eight.highS003,Eight.highS004,Eight.highS011,Eight.highS012,Eight.highS013,Eight.highS014,Eight.highS022,Eight.highS023,Eight.highS024,Eight.highS033,Eight.highS034,Eight.highS044,Eight.oddS000,Eight.oddS001,Eight.oddS002,Eight.oddS003,Eight.oddS011,Eight.oddS012,Eight.oddS013,Eight.oddS022,Eight.oddS023,Eight.oddS033]
  all_goals ring


private theorem eightLowPos (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1)
    (hs : 3*r≤1)
    (a : Fin 9 → ℝ) (ha : a≠0) :
    0<∑ i, ∑ j, a i*a j*eightLowArchive r d i j := by
  have hn : (a 0≠0 ∨ a 1≠0 ∨ a 2≠0 ∨ a 3≠0 ∨ a 4≠0) ∨ (a 5≠0 ∨ a 6≠0 ∨ a 7≠0 ∨ a 8≠0) := by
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
    · exact hh.2.2.2.1
    · exact hh.2.2.2.2
  have he : (∑ i,∑ j,a i*a j*eightLowArchive r d i j) =
      (Eight.lowS0 r d (a 0) (a 1) (a 2) (a 3) (a 4) + Eight.oddS0 r d (a 5) (a 6) (a 7) (a 8))/7 := by
    simp [Fin.sum_univ_succ,eightLowArchive,Eight.lowS0,Eight.oddS0]
    ring
  have hh := Eight.switchEight (switchedHole d r hr hfit) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) hn
  simp [Eight.evenForm,hs] at hh
  rw [he]
  exact div_pos hh (by norm_num)


private theorem eightHighPos (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1)
    (hs : ¬3*r≤1)
    (a : Fin 9 → ℝ) (ha : a≠0) :
    0<∑ i, ∑ j, a i*a j*eightHighArchive r d i j := by
  have hn : (a 0≠0 ∨ a 1≠0 ∨ a 2≠0 ∨ a 3≠0 ∨ a 4≠0) ∨ (a 5≠0 ∨ a 6≠0 ∨ a 7≠0 ∨ a 8≠0) := by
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
    · exact hh.2.2.2.1
    · exact hh.2.2.2.2
  have he : (∑ i,∑ j,a i*a j*eightHighArchive r d i j) =
      (Eight.highS0 r d (a 0) (a 1) (a 2) (a 3) (a 4) + Eight.oddS0 r d (a 5) (a 6) (a 7) (a 8))/7 := by
    simp [Fin.sum_univ_succ,eightHighArchive,Eight.highS0,Eight.oddS0]
    ring
  have hh := Eight.switchEight (switchedHole d r hr hfit) (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7) (a 8) hn
  simp [Eight.evenForm,hs] at hh
  rw [he]
  exact div_pos hh (by norm_num)


/-- Actual native index 8 on every strictly separated eccentric geometry. -/
theorem actualEighthEigenvalue (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    (1-r^2)*(admissibleDomain d r hr hfit).mu 8 < 32 := by
  by_cases hs : 3*r≤1
  · have h := sparseBudgetEigenvalue d r hr hfit 8 (by decide) eightLowBasis
      (eightLowArchive r d) (eightLowEntries d r) (eightLowPos d r hr hfit hs)
    norm_num at h
    exact h
  · have h := sparseBudgetEigenvalue d r hr hfit 8 (by decide) eightHighBasis
      (eightHighArchive r d) (eightHighEntries d r) (eightHighPos d r hr hfit hs)
    norm_num at h
    exact h

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.eightLowEntries
#print axioms EccentricPolya.SobolevTransverse.eightHighEntries
#print axioms EccentricPolya.SobolevTransverse.actualEighthEigenvalue
