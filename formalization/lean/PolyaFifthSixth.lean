import PolyaSparseBudget
import EccentricPolyaTrials

/-!
# Actual fifth and sixth eccentric Neumann indices

The two fixed basis families are exactly those in #217's generate.py:
even 1,X,X²−Y², and at k=6 the weighted real third harmonic;
odd Y,XY and the weighted imaginary third harmonic. Every scaled budget
entry is the kernel-checked value of the sparse real moment compiler.
-/
noncomputable section
set_option maxHeartbeats 120000000
set_option maxRecDepth 8192
open Set
namespace EccentricPolya.SobolevTransverse
open HighDimensionalNeumannPolya

def fifthBasis : Fin 6 → List TrialTerm :=
  ![[⟨0,0,1⟩],
    [⟨1,0,1⟩],
    [⟨2,0,1⟩,⟨0,2,-1⟩],
    [⟨0,1,1⟩],
    [⟨1,1,1⟩],
    [⟨2,1,6⟩,⟨0,3,-2⟩,⟨4,1,-3⟩,⟨2,3,-2⟩,⟨0,5,1⟩]]

def sixthBasis : Fin 7 → List TrialTerm :=
  ![[⟨0,0,1⟩],
    [⟨1,0,1⟩],
    [⟨2,0,1⟩,⟨0,2,-1⟩],
    [⟨3,0,2⟩,⟨1,2,-6⟩,⟨5,0,-1⟩,⟨3,2,2⟩,⟨1,4,3⟩],
    [⟨0,1,1⟩],
    [⟨1,1,1⟩],
    [⟨2,1,6⟩,⟨0,3,-2⟩,⟨4,1,-3⟩,⟨2,3,-2⟩,⟨0,5,1⟩]]

def fifthArchive (r d : ℝ) : Fin 6 → Fin 6 → ℝ :=
  ![![even5p r d,even5q r d,even5u r d,0,0,0 ],
    ![even5q r d,even5s r d,even5v r d,0,0,0 ],
    ![even5u r d,even5v r d,even5w r d,0,0,0 ],
    ![0,0,0,odd5p r d,odd5q r d,odd5u r d ],
    ![0,0,0,odd5q r d,odd5s r d,odd5v r d ],
    ![0,0,0,odd5u r d,odd5v r d,odd5w r d ]]

def sixthArchive (r d : ℝ) : Fin 7 → Fin 7 → ℝ :=
  ![![even6p r d,even6q r d,even6u r d,even6i r d,0,0,0 ],
    ![even6q r d,even6s r d,even6v r d,even6j r d,0,0,0 ],
    ![even6u r d,even6v r d,even6w r d,even6l r d,0,0,0 ],
    ![even6i r d,even6j r d,even6l r d,even6m r d,0,0,0 ],
    ![0,0,0,0,odd6p r d,odd6q r d,odd6u r d ],
    ![0,0,0,0,odd6q r d,odd6s r d,odd6v r d ],
    ![0,0,0,0,odd6u r d,odd6v r d,odd6w r d ]]

private theorem fifthValid (i : Fin 6) : validTerms 5 (fifthBasis i) := by
  fin_cases i <;> simp [validTerms,fifthBasis]

private theorem sixthValid (i : Fin 7) : validTerms 5 (sixthBasis i) := by
  fin_cases i <;> simp [validTerms,sixthBasis]

/-- Every fifth-index archived coefficient is its true physical budget. -/
theorem fifthEntries (d r : ℝ) (i j : Fin 6) :
    sparseBudget d r 5 (fifthBasis i) (fifthBasis j)=fifthArchive r d i j := by
  rw [sparseBudgetDegreeTen _ _ _ _ _ (fifthValid i) (fifthValid j)]
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [degreeTenBudget,degreeTenTerms,termsMul,termMul,termsPartial,termPartial,
      fifthBasis,fifthArchive,Fin.sum_univ_two,degreeTenMoment,
      even5p,even5q,even5s,even5u,even5v,even5w,odd5p,odd5q,odd5s,odd5u,odd5v,odd5w]
  all_goals ring

/-- Every sixth-index archived coefficient is its true physical budget. -/
theorem sixthEntries (d r : ℝ) (i j : Fin 7) :
    sparseBudget d r 6 (sixthBasis i) (sixthBasis j)=sixthArchive r d i j := by
  rw [sparseBudgetDegreeTen _ _ _ _ _ (sixthValid i) (sixthValid j)]
  fin_cases i <;> fin_cases j
  all_goals
    norm_num [degreeTenBudget,degreeTenTerms,termsMul,termMul,termsPartial,termPartial,
      sixthBasis,sixthArchive,Fin.sum_univ_two,degreeTenMoment,
      even6p,even6q,even6s,even6u,even6v,even6w,even6i,even6j,even6l,even6m,odd6p,odd6q,odd6s,odd6u,odd6v,odd6w]
  all_goals ring

private theorem nativeHole (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    EccentricPolya.Hole r d := by
  have h1 : r<1 := by linarith [abs_nonneg d]
  refine ⟨hr,h1,?_⟩
  rw [← sq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr (by linarith)

private theorem fifthArchivePos (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1)
    (a : Fin 6 → ℝ) (ha : a≠0) :
    0< ∑ i,∑ j, a i*a j*fifthArchive r d i j := by
  have hn : (a 0≠0 ∨ a 1≠0 ∨ a 2≠0) ∨ (a 3≠0 ∨ a 4≠0 ∨ a 5≠0) := by
    by_contra! hh
    apply ha
    funext i
    fin_cases i
    · exact hh.1.1
    · exact hh.1.2.1
    · exact hh.1.2.2
    · exact hh.2.1
    · exact hh.2.2.1
    · exact hh.2.2.2
  have he : (∑ i,∑ j, a i*a j*fifthArchive r d i j) =
      even5 r d (a 0) (a 1) (a 2)+odd5 r d (a 3) (a 4) (a 5) := by
    simp [Fin.sum_univ_succ,fifthArchive,even5,odd5]
    ring
  rw [he]
  exact sixModeCertificate (nativeHole d r hr hfit) _ _ _ _ _ _ hn

private theorem sixthArchivePos (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1)
    (a : Fin 7 → ℝ) (ha : a≠0) :
    0< ∑ i,∑ j, a i*a j*sixthArchive r d i j := by
  have hn : (a 0≠0 ∨ a 1≠0 ∨ a 2≠0 ∨ a 3≠0) ∨ (a 4≠0 ∨ a 5≠0 ∨ a 6≠0) := by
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
    · exact hh.2.2.2
  have he : (∑ i,∑ j, a i*a j*sixthArchive r d i j) =
      even6 r d (a 0) (a 1) (a 2) (a 3)+odd6 r d (a 4) (a 5) (a 6) := by
    simp [Fin.sum_univ_succ,sixthArchive,even6,odd6]
    ring
  rw [he]
  exact sevenModeCertificate (nativeHole d r hr hfit) _ _ _ _ _ _ _ hn

/-- Actual native index 5, every strictly separated eccentric geometry. -/
theorem actualFifthEigenvalue (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    (1-r^2)*(admissibleDomain d r hr hfit).mu 5 < 20 := by
  have h := sparseBudgetEigenvalue d r hr hfit 5 (by decide) fifthBasis
    (fifthArchive r d) (fifthEntries d r) (fifthArchivePos d r hr hfit)
  norm_num at h
  exact h

/-- Actual native index 6, every strictly separated eccentric geometry. -/
theorem actualSixthEigenvalue (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    (1-r^2)*(admissibleDomain d r hr hfit).mu 6 < 24 := by
  have h := sparseBudgetEigenvalue d r hr hfit 6 (by decide) sixthBasis
    (sixthArchive r d) (sixthEntries d r) (sixthArchivePos d r hr hfit)
  norm_num at h
  exact h

end EccentricPolya.SobolevTransverse
#print axioms EccentricPolya.SobolevTransverse.fifthEntries
#print axioms EccentricPolya.SobolevTransverse.sixthEntries
#print axioms EccentricPolya.SobolevTransverse.actualFifthEigenvalue
#print axioms EccentricPolya.SobolevTransverse.actualSixthEigenvalue
