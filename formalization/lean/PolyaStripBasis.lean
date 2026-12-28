import PolyaStripReal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Concrete basis data for the exact strip certificate

The same real polynomial carrier and its actual disk integrals satisfy
every field of the original #217 BasisData interface. Reflection is a
real equidistributed conjugation; both symbolic partials transform with
their correct signs. The only remaining variational premise is the
actual spectral gap projection (not assumed by this construction).
-/
noncomputable section
set_option maxHeartbeats 10000000
open Set MeasureTheory Complex
open scoped ComplexConjugate
namespace EccentricPolya.StripBasis
open Trial DiskForms StripRaw StripReal Analytic

def mirrorAlg : Poly →ₐ[ℝ] Poly :=
  MvPolynomial.aeval (fun i : Fin 2 =>
    if i=0 then MvPolynomial.X 0 else -MvPolynomial.X 1)

def mirror : Poly →ₗ[ℝ] Poly := mirrorAlg.toLinearMap

theorem mirror_eval (p : Poly) (z : ℂ) :
    ev z (mirror p)=ev (conj z) p := by
  change ev z (mirrorAlg p)=ev (conj z) p
  induction p using MvPolynomial.induction_on with
  | C a => simp [ev,mirrorAlg]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
      rw [map_mul,map_mul,hp,map_mul]
      congr 1
      fin_cases i <;> simp [mirrorAlg,ev,coords]

private theorem eval_injective (p q : Poly) (h : ∀ z,ev z p=ev z q) : p=q := by
  apply MvPolynomial.funext
  intro x
  have hx : coords (⟨x 0,x 1⟩:ℂ)=x := by
    funext i
    fin_cases i <;> simp [coords]
  simpa only [ev,hx,MvPolynomial.aeval_eq_eval] using h (⟨x 0,x 1⟩:ℂ)

private theorem mode_conj (a b : ℕ) (z : ℂ) :
    mode a b (conj z)=conj (mode a b z) := by simp [mode,map_mul,map_pow]

theorem mirror_even (a b : ℕ) : mirror (realMode 0 a b)=(1:ℝ) • realMode 0 a b := by
  apply eval_injective
  intro z
  rw [mirror_eval,ev_mode,mode_conj]
  simp [comp,ev_mode]

theorem mirror_odd (a b : ℕ) : mirror (realMode 1 a b)=(-1:ℝ) • realMode 1 a b := by
  apply eval_injective
  intro z
  rw [mirror_eval,ev_mode,mode_conj]
  simp [comp,ev_mode]

private theorem mirror_C (a : ℝ) :
    mirrorAlg (MvPolynomial.C a)=MvPolynomial.C a := by simp [mirrorAlg]

private theorem mirror_X (i : Fin 2) :
    mirrorAlg (MvPolynomial.X i) =
      if i=0 then MvPolynomial.X 0 else -MvPolynomial.X 1 := by simp [mirrorAlg]

theorem mirror_partial_x (p : Poly) :
    MvPolynomial.pderiv 0 (mirror p)=mirror (MvPolynomial.pderiv 0 p) := by
  change MvPolynomial.pderiv 0 (mirrorAlg p)=mirrorAlg (MvPolynomial.pderiv 0 p)
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
      rw [map_mul,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul,hp,
        map_add,map_mul,map_mul,mirror_X]
      fin_cases i <;> simp [MvPolynomial.pderiv_X]

theorem mirror_partial_y (p : Poly) :
    MvPolynomial.pderiv 1 (mirror p)=-mirror (MvPolynomial.pderiv 1 p) := by
  change MvPolynomial.pderiv 1 (mirrorAlg p)=-mirrorAlg (MvPolynomial.pderiv 1 p)
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq,neg_add_rev,add_comm]
  | mul_X p i hp =>
      rw [map_mul,MvPolynomial.pderiv_mul,MvPolynomial.pderiv_mul,hp,
        map_add,map_mul,map_mul,mirror_X]
      fin_cases i <;> simp [MvPolynomial.pderiv_X] <;> ring

/-- Conjugation preserves the actual shifted disk measure, including
the outer disk and both strip enclosing disks. -/
theorem integral_mirror (c R : ℝ) (g : ℂ → ℝ) :
    (∫ z in Metric.ball (c:ℂ) R,g (conj z)) =
      ∫ z in Metric.ball (c:ℂ) R,g z := by
  have hmp : MeasurePreserving (fun z : ℂ => conj z) volume volume :=
    Complex.conjLIE.measurePreserving
  have he : MeasurableEmbedding (fun z : ℂ => conj z) :=
    Complex.conjLIE.toHomeomorph.measurableEmbedding
  have hs : (fun z : ℂ => conj z) ⁻¹' Metric.ball (c:ℂ) R=Metric.ball (c:ℂ) R := by
    ext z
    have hd : dist (conj z) (c:ℂ)=dist z (c:ℂ) := by
      simpa using Complex.conjLIE.isometry.dist_eq z (c:ℂ)
    simp [Metric.mem_ball,hd]
  have h := hmp.setIntegral_preimage_emb he g (Metric.ball (c:ℂ) R)
  rwa [hs] at h

theorem mass_mirror (c R : ℝ) (p q : Poly) :
    mass c R (mirror p) (mirror q)=mass c R p q := by
  rw [massApply,massApply]
  simp_rw [mirror_eval]
  congr 1
  exact integral_mirror (c/Trial.q) (R/Trial.q) (fun z => ev z p*ev z q)

theorem energy_mirror (c R : ℝ) (p q : Poly) :
    energy c R (mirror p) (mirror q)=energy c R p q := by
  rw [energyApply,energyApply,mirror_partial_x,mirror_partial_x,mirror_partial_y,mirror_partial_y]
  simp_rw [map_neg,mirror_eval,neg_mul_neg]
  congr 1
  exact integral_mirror (c/Trial.q) (R/Trial.q) (fun z =>
    ev z (MvPolynomial.pderiv 0 p)*ev z (MvPolynomial.pderiv 0 q) +
    ev z (MvPolynomial.pderiv 1 p)*ev z (MvPolynomial.pderiv 1 q))

def modeList (s : Cell) (o : ℕ) : List Poly :=
  (List.range (dim s.k o)).map fun i =>
    realMode o (mon s.k o i).1 (mon s.k o i).2

theorem modeList_length (s : Cell) (o : ℕ) : (modeList s o).length=dim s.k o := by
  simp [modeList]

theorem list_represents (s : Cell) (hv : Valid s) (o : ℕ) (ho : o≤1) :
    Represents (lower mass energy s) (modeList s o) (Trial.matrix s o) := by
  unfold Represents
  apply List.ext_getElem
  · simp [Trial.matrix,modeList]
  · intro i hi hj
    have hni : i<dim s.k o := by simpa [Trial.matrix] using hi
    simp only [Trial.matrix,modeList,List.getElem_map,List.getElem_range]
    apply List.ext_getElem
    · simp [gramRow]
    · intro j hi' hj'
      have hnj : j<dim s.k o := by simpa [gramRow] using hi'
      simp only [List.getElem_map,List.getElem_range]
      exact (real_lower s hv o i j ho hni hnj).symm

/-- The original complete physical basis-data interface now has an actual
unconditional witness; it is not a hypothesis on the 27 cells. -/
def actualBasisData : BasisData mass energy where
  mirror := mirror
  even := fun s => modeList s 0
  odd := fun s => modeList s 1
  plus := by
    intro s u hu
    unfold modeList at hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact mirror_even _ _
  minus := by
    intro s u hu
    unfold modeList at hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact mirror_odd _ _
  massSymm := mass_mirror
  energySymm := energy_mirror
  realPart := fun s hv => list_represents s hv 0 (by decide)
  imagPart := fun s hv => list_represents s hv 1 (by decide)

/-- All checker and geometric basis premises of the original strip
variational implication are discharged. Only the genuine spectral
orthogonality/Rayleigh premise remains here. -/
theorem actual_variational_of_gap (k : ℕ) (d r μ : ℝ)
    (hr : 0<r) (hsmall : r<1) (hd : 0≤d) (hfit : d≤1-r)
    (gap : Gap mass energy k r d μ) :
    Variational k r d μ :=
  variational hr hsmall hd hfit massNested energyNested actualBasisData gap

end EccentricPolya.StripBasis
#print axioms EccentricPolya.StripBasis.mirror_eval
#print axioms EccentricPolya.StripBasis.mirror_even
#print axioms EccentricPolya.StripBasis.mirror_odd
#print axioms EccentricPolya.StripBasis.mirror_partial_x
#print axioms EccentricPolya.StripBasis.mirror_partial_y
#print axioms EccentricPolya.StripBasis.integral_mirror
#print axioms EccentricPolya.StripBasis.mass_mirror
#print axioms EccentricPolya.StripBasis.energy_mirror
#print axioms EccentricPolya.StripBasis.list_represents
#print axioms EccentricPolya.StripBasis.actualBasisData
#print axioms EccentricPolya.StripBasis.actual_variational_of_gap
