import PolyaStripBasis
import PolyaFiniteGramMinMax

/-!
# Actual spectral interpretation of the archived strip cells

The original real coefficient projection is replaced by an explicit
k+1 dimensional polynomial subspace; the native complex Sobolev
min–max theorem handles complexification and injectivity. No supplied
orthogonality/energy-gap hypothesis is used.
-/
noncomputable section
set_option maxHeartbeats 12000000
open Set MeasureTheory Complex
namespace EccentricPolya.StripNative
open Trial DiskForms StripBasis Analytic SobolevTransverse
open NeumannProduct (Point)

private theorem form_sum {n : ℕ} (B : Form Poly) (p : Fin n → Poly) (a : Fin n → ℝ) :
    B (∑ i,a i • p i) (∑ i,a i • p i) =
      ∑ i,∑ j,a i*a j*B (p i) (p j) := by
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def pooled (s : Cell) (V W : Block) :
    (Coeff V.length × Coeff W.length) →ₗ[ℝ] Poly :=
  (synth (modeList s 0) V).coprod (synth (modeList s 1) W)

theorem pooled_positive (s : Cell) (V W : Block) (hv : Valid s)
    (he : Good (Trial.matrix s 0) V) (ho : Good (Trial.matrix s 1) W)
    (x : Coeff V.length × Coeff W.length) (hx : x≠0) :
    0<lower mass energy s (pooled s V W x) (pooled s V W x) := by
  let B := lower mass energy s
  let u := synth (modeList s 0) V x.1
  let v := synth (modeList s 1) W x.2
  have inv (p q : Poly) : B (mirror p) (mirror q)=B p q := by
    simp only [B,lower,LinearMap.sub_apply,LinearMap.smul_apply,mass_mirror,energy_mirror]
  have hu : mirror u=u := by
    simpa [u] using reflected mirror (modeList s 0) 1 (actualBasisData.plus s) V x.1
  have hv' : mirror v=-v := by
    simpa [v] using reflected mirror (modeList s 1) (-1) (actualBasisData.minus s) W x.2
  have h1 := inv u v
  have h2 := inv v u
  rw [hu,hv',map_neg] at h1
  rw [hu,hv',map_neg,LinearMap.neg_apply] at h2
  change 0<B (u+v) (u+v)
  simp only [map_add,LinearMap.add_apply]
  suffices 0<B u u+B v v by linarith
  by_cases hzero : x.1=0
  · have hz : x.2≠0 := fun h => hx (Prod.ext hzero h)
    have hpos := positive (list_represents s hv 1 (by decide)) ho x.2 hz
    simpa [B,u,v,hzero] using hpos
  by_cases hzero' : x.2=0
  · have hpos := positive (list_represents s hv 0 (by decide)) he x.1 hzero
    simpa [B,u,v,hzero'] using hpos
  exact add_pos (positive (list_represents s hv 0 (by decide)) he x.1 hzero)
    (positive (list_represents s hv 1 (by decide)) ho x.2 hzero')

/-- Explicit prefix injection, then zero padding, into the two parity blocks. -/
def pad (n m j : ℕ) : (Fin j → ℝ) →ₗ[ℝ] (Coeff n × Coeff m) where
  toFun a := (fun i => if h : i.val<j then a ⟨i.val,h⟩ else 0,
    fun i => if h : n+i.val<j then a ⟨n+i.val,h⟩ else 0)
  map_add' a b := by
    apply Prod.ext
    · funext i
      by_cases h : i.val<j <;> simp [h]
    · funext i
      by_cases h : n+i.val<j <;> simp [h]
  map_smul' c a := by
    apply Prod.ext
    · funext i
      by_cases h : i.val<j <;> simp [h]
    · funext i
      by_cases h : n+i.val<j <;> simp [h]

theorem pad_injective (n m j : ℕ) (h : j≤n+m) : Function.Injective (pad n m j) := by
  intro a b hab
  funext i
  by_cases hi : i.val<n
  · let v : Fin n := ⟨i.val,hi⟩
    have hh := congrFun (congrArg Prod.fst hab) v
    simpa [pad,v,i.isLt] using hh
  · let v : Fin m := ⟨i.val-n,by omega⟩
    have hh := congrFun (congrArg Prod.snd hab) v
    have he : n+(i.val-n)=i.val := by omega
    simpa [pad,v,he,i.isLt] using hh

/-- An actual positive polynomial family of exactly k+1 coordinates,
obtained from the two archived positive parity blocks. -/
theorem exact_family (s : Cell) (V W : Block) (hv : Valid s)
    (he : Good (Trial.matrix s 0) V) (ho : Good (Trial.matrix s 1) W)
    (hdim : s.k < V.length+W.length) :
    ∃ p : Fin (s.k+1) → Poly, ∀ a : Fin (s.k+1) → ℝ, a≠0 →
      0<lower mass energy s (∑ i,a i • p i) (∑ i,a i • p i) := by
  classical
  let L := (pooled s V W).comp (pad V.length W.length (s.k+1))
  let p := fun i : Fin (s.k+1) => L (Pi.single i (1:ℝ))
  refine ⟨p,?_⟩
  intro a ha
  have ha' : pad V.length W.length (s.k+1) a ≠ 0 := by
    intro hz
    apply ha
    exact pad_injective V.length W.length (s.k+1) (by omega) (by simpa using hz)
  have hsum : (∑ i,a i • p i)=L a := by
    unfold p
    simp_rw [← map_smul,← map_sum]
    congr 1
    funext i
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  rw [hsum]
  exact pooled_positive s V W hv he ho _ ha'

/-- The two disk containments are the actual analytic lower bound on a
single polynomial's true Rayleigh budget. No eigenprojection is needed. -/
theorem lower_to_shell (s : Cell) (hv : Valid s) (d r : ℝ)
    (hr : 0<r) (hfit : |d|+r<1) (hl : (s.l:ℝ)≤100000*r)
    (big : |200000*d-((s.a:ℝ)+s.b)|+200000*r≤2*(s.h:ℝ)+s.b-s.a)
    (little : |200000*d-((s.a:ℝ)+s.b)|+(2*(s.l:ℝ)+s.a-s.b)≤200000*r)
    (u : Poly) (hpos : 0<lower mass energy s u u) :
    0<4*(s.k:ℝ)*shell mass d r u u-(1-r^2)*shell energy d r u u := by
  have hr1 : r<1 := by linarith [abs_nonneg d]
  have outer : |200000*d-0|+200000*r≤200000 := by
    rw [sub_zero,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤200000)]
    linarith
  have ma := massNested _ _ _ _ (by positivity : 0≤200000*r) big u
  have rad : 0≤2*(s.l:ℝ)+s.a-s.b := by
    have h := hv.2.2.2.2.2.1
    have h' : s.b≤2*s.l+s.a := by omega
    have h'' : (s.b:ℝ)≤2*(s.l:ℝ)+s.a := by exact_mod_cast h'
    linarith
  rw [abs_sub_comm] at little
  have ea := energyNested _ _ _ _ rad little u
  have en := energyNested _ _ _ _ (by positivity : 0≤200000*r) outer u
  have weight : 0≤1-r^2 := by nlinarith
  have boost : 1-r^2≤1-((s.l:ℝ)/100000)^2 := by
    have z : (s.l:ℝ)/100000≤r := by linarith
    nlinarith [show 0≤(s.l:ℝ)/100000 by positivity]
  simp only [lower,shell,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at hpos ⊢
  linarith only [hpos,mul_le_mul_of_nonneg_left ma (by positivity : 0≤4*(s.k:ℝ)),
    mul_le_mul_of_nonneg_left ea weight,
    mul_le_mul_of_nonneg_right boost (sub_nonneg.mpr (ea.trans en))]

private theorem ev_native (z : ℂ) (p : Poly) :
    ev z p=polynomial p (repr z) := by
  have h : coords z=fun i : Fin 2 => repr z i := by
    funext i
    fin_cases i <;> simp [coords,Complex.orthonormalBasisOneI_repr_apply]
  simp [ev,polynomial,h]

private theorem realIntOnDisk {f : ℂ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Metric.ball (0:ℂ) 1) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (0:ℂ) 1)).mono_set
    Metric.ball_subset_closedBall

theorem mass_shell_native (d r : ℝ) (hfit : |d|+r<1) (p q : Poly) :
    shell mass d r p q = scale *
      (∫ x in (domain d r : Set (Point 2)), polynomial p x*polynomial q x) := by
  unfold shell
  simp only [LinearMap.sub_apply]
  rw [massApply,massApply,← mul_sub,transferIntegral]
  congr 1
  norm_num [Trial.q]
  simp_rw [← ev_native]
  have hf : IntegrableOn (fun z : ℂ => ev z p*ev z q) (Metric.ball (0:ℂ) 1) :=
    realIntOnDisk ((evContinuous p).mul (evContinuous q))
  exact (DiskMoments.drumIntegral d r hfit hf).symm

theorem energy_shell_native (d r : ℝ) (hfit : |d|+r<1) (p q : Poly) :
    shell energy d r p q = scale *
      (∑ l : Fin 2,∫ x in (domain d r : Set (Point 2)),
        polynomial (MvPolynomial.pderiv l p) x*polynomial (MvPolynomial.pderiv l q) x) := by
  unfold shell
  simp only [LinearMap.sub_apply]
  rw [energyApply,energyApply,← mul_sub,Fin.sum_univ_two,transferIntegral,transferIntegral]
  congr 1
  norm_num [Trial.q]
  simp_rw [← ev_native]
  have h0 : IntegrableOn (fun z : ℂ => ev z (MvPolynomial.pderiv 0 p)*
      ev z (MvPolynomial.pderiv 0 q)) (Metric.ball (0:ℂ) 1) :=
    realIntOnDisk ((evContinuous _).mul (evContinuous _))
  have h1 : IntegrableOn (fun z : ℂ => ev z (MvPolynomial.pderiv 1 p)*
      ev z (MvPolynomial.pderiv 1 q)) (Metric.ball (0:ℂ) 1) :=
    realIntOnDisk ((evContinuous _).mul (evContinuous _))
  have hs : DiskMoments.drum d r ⊆ Metric.ball (0:ℂ) 1 := by
    unfold DiskMoments.drum
    exact sdiff_subset
  have h0' := h0.mono_set hs
  have h1' := h1.mono_set hs
  rw [← integral_add h0' h1']
  have hv : IntegrableOn (fun z : ℂ => ev z (MvPolynomial.pderiv 0 p)*
      ev z (MvPolynomial.pderiv 0 q)+ev z (MvPolynomial.pderiv 1 p)*
      ev z (MvPolynomial.pderiv 1 q)) (Metric.ball (0:ℂ) 1) := h0.add h1
  exact (DiskMoments.drumIntegral d r hfit hv).symm

/-- Every certified strip-cell positive form gives the genuine native
eccentric Neumann eigenvalue bound. The only supplied positivity is the
original exact integer checker certificate, not an analytic assumption. -/
theorem native_cell (s : Cell) (V W : Block) (hv : Valid s)
    (he : Good (Trial.matrix s 0) V) (ho : Good (Trial.matrix s 1) W)
    (hdim : s.k < V.length+W.length) (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1)
    (hl : (s.l:ℝ)≤100000*r)
    (big : |200000*d-((s.a:ℝ)+s.b)|+200000*r≤2*(s.h:ℝ)+s.b-s.a)
    (little : |200000*d-((s.a:ℝ)+s.b)|+(2*(s.l:ℝ)+s.a-s.b)≤200000*r) :
    (1-r^2)*(admissibleDomain d r hr hfit).mu s.k<4*(s.k:ℝ) := by
  obtain ⟨p,hp⟩ := exact_family s V W hv he ho hdim
  have hr1 : r<1 := by linarith [abs_nonneg d]
  have hq : 0<1-r^2 := by nlinarith
  have hk := hv.2.2.2.2.2.2.1
  let E := 4*(s.k:ℝ)/(1-r^2)
  have hE : 0<E := by dsimp [E]; positivity
  have hscale : 0<scale := by unfold scale Trial.unit Trial.den Trial.q; positivity
  have hv' := polynomialGramEigenvalue d r hr hfit p E hE (by
    intro a ha
    let B : Form Poly := (4*(s.k:ℝ)) • shell mass d r-(1-r^2) • shell energy d r
    have h := lower_to_shell s hv d r hr hfit hl big little _ (hp a ha)
    change 0<B (∑ i,a i • p i) (∑ i,a i • p i) at h
    rw [form_sum] at h
    unfold B at h
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul] at h
    simp_rw [mass_shell_native d r hfit,energy_shell_native d r hfit] at h
    unfold coefficientForm
    have heq (i j : Fin (s.k+1)) :
        4*(s.k:ℝ)*(scale*(∫ x in (domain d r : Set (Point 2)),polynomial (p i) x*polynomial (p j) x)) -
        (1-r^2)*(scale*(∑ l : Fin 2,∫ x in (domain d r : Set (Point 2)),
          polynomial (MvPolynomial.pderiv l (p i)) x*polynomial (MvPolynomial.pderiv l (p j)) x)) =
        (scale*(1-r^2))*(E*(∫ x in (domain d r : Set (Point 2)),polynomial (p i) x*polynomial (p j) x) -
          ∑ l : Fin 2,∫ x in (domain d r : Set (Point 2)),
            polynomial (MvPolynomial.pderiv l (p i)) x*polynomial (MvPolynomial.pderiv l (p j)) x) := by
      dsimp [E]
      field_simp [hq.ne']
    simp_rw [heq] at h
    have hpull : (∑ i,∑ j,a i*a j*((scale*(1-r^2))*
      (E*(∫ x in (domain d r : Set (Point 2)),polynomial (p i) x*polynomial (p j) x) -
        ∑ l : Fin 2,∫ x in (domain d r : Set (Point 2)),
          polynomial (MvPolynomial.pderiv l (p i)) x*polynomial (MvPolynomial.pderiv l (p j)) x))) =
      (scale*(1-r^2))*(∑ i,∑ j,a i*a j*(E*(∫ x in (domain d r : Set (Point 2)),
        polynomial (p i) x*polynomial (p j) x) -
        ∑ l : Fin 2,∫ x in (domain d r : Set (Point 2)),
          polynomial (MvPolynomial.pderiv l (p i)) x*polynomial (MvPolynomial.pderiv l (p j)) x)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hpull] at h
    exact pos_of_mul_pos_right h (mul_nonneg hscale.le hq.le))
  have h := (lt_div_iff₀ hq).mp hv'
  rwa [mul_comm] at h

/-- The original variational hypothesis at the actual eigenvalue is now
discharged without an external spectral projection. -/
theorem native_variational (k : ℕ) (d r : ℝ) (hr : 0<r) (hfit : |d|+r<1) :
    Variational k r d ((admissibleDomain d r hr hfit).mu k) := by
  intro s V W valid eq dim lo _ big little he ho
  subst k
  exact native_cell s V W valid he ho dim d r hr hfit lo big little

theorem native_strip (k l h : ℕ) (d r : ℝ) (hr : 0<r) (hd : 0≤d) (hfit : |d|+r<1)
    (tile : Tile k l h 0 (100000-l))
    (lo : (l:ℝ)^2≤r^2*10000000000) (hi : r^2*10000000000≤(h:ℝ)^2) :
    (1-r^2)*(admissibleDomain d r hr hfit).mu k < 4*(k:ℝ) := by
  apply stripBound tile (native_variational k d r hr hfit) hr hd _ lo hi
  rw [abs_of_nonneg hd] at hfit
  linarith

end EccentricPolya.StripNative
#print axioms EccentricPolya.StripNative.pooled_positive
#print axioms EccentricPolya.StripNative.pad_injective
#print axioms EccentricPolya.StripNative.exact_family
#print axioms EccentricPolya.StripNative.lower_to_shell
#print axioms EccentricPolya.StripNative.mass_shell_native
#print axioms EccentricPolya.StripNative.energy_shell_native
#print axioms EccentricPolya.StripNative.native_cell
#print axioms EccentricPolya.StripNative.native_variational
#print axioms EccentricPolya.StripNative.native_strip
