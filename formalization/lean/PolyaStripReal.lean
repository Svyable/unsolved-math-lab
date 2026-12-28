import PolyaStripRaw
import PolyaDiskForms
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Concrete real polynomial realization of every strip Gram entry

The real/imaginary pair recursion uses the existing native real
MvPolynomial carrier. The coordinate derivative theorem identifies its
symbolic partials with the actual complex monomial line derivatives.
The archived parity matrix is therefore a true real mass/energy lower
form, not just a complex formal expression.
-/
noncomputable section
set_option maxHeartbeats 12000000
open Set MeasureTheory Complex
open scoped ComplexConjugate
namespace EccentricPolya.StripReal
open Trial DiskForms StripRaw

abbrev PP := Poly × Poly

def pmul (p q : PP) : PP :=
  (p.1*q.1-p.2*q.2,p.1*q.2+p.2*q.1)

def ppow (p : PP) : ℕ → PP
  | 0 => (1,0)
  | n+1 => pmul (ppow p n) p

def zp : PP := (MvPolynomial.X 0,MvPolynomial.X 1)
def zb : PP := (MvPolynomial.X 0,-MvPolynomial.X 1)

def peval (z : ℂ) (p : PP) : ℂ := ⟨ev z p.1,ev z p.2⟩

theorem peval_mul (z : ℂ) (p q : PP) :
    peval z (pmul p q)=peval z p*peval z q := by
  apply Complex.ext
  · simp [peval,pmul,Complex.mul_re]
  · simp [peval,pmul,Complex.mul_im]

theorem peval_pow (z : ℂ) (p : PP) (n : ℕ) :
    peval z (ppow p n)=(peval z p)^n := by
  induction n with
  | zero => apply Complex.ext <;> simp [peval,ppow]
  | succ n ih => rw [ppow,peval_mul,ih,pow_succ]

private theorem peval_z (z : ℂ) : peval z zp=z := by
  apply Complex.ext <;> simp [peval,zp,ev,coords]

private theorem peval_zb (z : ℂ) : peval z zb=conj z := by
  apply Complex.ext <;> simp [peval,zb,ev,coords]

def modePair (a b : ℕ) : PP := pmul (ppow zp a) (ppow zb b)

theorem peval_mode (z : ℂ) (a b : ℕ) : peval z (modePair a b)=mode a b z := by
  rw [modePair,peval_mul,peval_pow,peval_pow,peval_z,peval_zb]
  rfl

def comp (o : ℕ) (z : ℂ) : ℝ := if o=0 then z.re else z.im

def realMode (o a b : ℕ) : Poly :=
  MvPolynomial.C (Real.sqrt 2) *
    (if o=0 then (modePair a b).1 else (modePair a b).2)

theorem ev_mode (z : ℂ) (o a b : ℕ) :
    ev z (realMode o a b)=Real.sqrt 2*comp o (mode a b z) := by
  have hr := congrArg Complex.re (peval_mode z a b)
  have hi := congrArg Complex.im (peval_mode z a b)
  change ev z (modePair a b).1=(mode a b z).re at hr
  change ev z (modePair a b).2=(mode a b z).im at hi
  have hk : ev z (MvPolynomial.C (Real.sqrt 2))=Real.sqrt 2 := by simp [ev]
  unfold realMode comp
  rw [map_mul,hk]
  by_cases ho : o=0
  · simp [ho,hr]
  · simp [ho,hi]

private theorem coord_hor (z : ℂ) (t : ℝ) :
    (fun i : Fin 2 => coords z i + if i=0 then t else 0)=coords (z+(t:ℂ)) := by
  funext i
  fin_cases i <;> simp [coords,Complex.add_re,Complex.add_im]

private theorem coord_ver (z : ℂ) (t : ℝ) :
    (fun i : Fin 2 => coords z i + if i=1 then t else 0)=coords (z+I*(t:ℂ)) := by
  funext i
  fin_cases i <;> simp [coords,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

private theorem re_deriv {f : ℝ → ℂ} {v : ℂ} (h : HasDerivAt f v 0) :
    HasDerivAt (fun t => (f t).re) v.re 0 := by
  simpa [Function.comp_def,ContinuousLinearMap.comp_apply] using
    (Complex.reCLM.hasFDerivAt.comp (0:ℝ) h.hasFDerivAt).hasDerivAt

private theorem im_deriv {f : ℝ → ℂ} {v : ℂ} (h : HasDerivAt f v 0) :
    HasDerivAt (fun t => (f t).im) v.im 0 := by
  simpa [Function.comp_def,ContinuousLinearMap.comp_apply] using
    (Complex.imCLM.hasFDerivAt.comp (0:ℝ) h.hasFDerivAt).hasDerivAt

private theorem comp_deriv (o : ℕ) {f : ℝ → ℂ} {v : ℂ} (h : HasDerivAt f v 0) :
    HasDerivAt (fun t => comp o (f t)) (comp o v) 0 := by
  by_cases ho : o=0
  · simpa [comp,ho] using re_deriv h
  · simpa [comp,ho] using im_deriv h

theorem ev_partial_x (z : ℂ) (o a b : ℕ) :
    ev z (MvPolynomial.pderiv 0 (realMode o a b)) =
      Real.sqrt 2*comp o (dx a b z) := by
  have h := coordinateDerivative (realMode o a b) (coords z) 0
  simp_rw [coord_hor] at h
  have hh : HasDerivAt (fun t : ℝ => ev (z+(t:ℂ)) (realMode o a b))
      (ev z (MvPolynomial.pderiv 0 (realMode o a b))) 0 := by
    exact h
  have hi := (comp_deriv o (horizontal a b z)).const_mul (Real.sqrt 2)
  simp_rw [ev_mode] at hh
  exact hh.unique hi

theorem ev_partial_y (z : ℂ) (o a b : ℕ) :
    ev z (MvPolynomial.pderiv 1 (realMode o a b)) =
      Real.sqrt 2*comp o (dy a b z) := by
  have h := coordinateDerivative (realMode o a b) (coords z) 1
  simp_rw [coord_ver] at h
  have hh : HasDerivAt (fun t : ℝ => ev (z+I*(t:ℂ)) (realMode o a b))
      (ev z (MvPolynomial.pderiv 1 (realMode o a b))) 0 := by
    exact h
  have hi := (comp_deriv o (vertical a b z)).const_mul (Real.sqrt 2)
  simp_rw [ev_mode] at hh
  exact hh.unique hi

private theorem mode_swap (a b : ℕ) (z : ℂ) : mode b a z=conj (mode a b z) := by
  simp [mode,map_mul,map_pow,mul_comm]

private theorem dx_swap (a b : ℕ) (z : ℂ) : dx b a z=conj (dx a b z) := by
  simp [dx,dz,db,map_add,map_mul,map_pow]
  ring

private theorem dy_swap (a b : ℕ) (z : ℂ) : dy b a z=conj (dy a b z) := by
  simp [dy,dz,db,map_sub,map_mul,map_pow,Complex.conj_I]
  ring

def parity (o : ℕ) (u v : ℂ) : ℂ := if o=0 then u+v else u-v

theorem comp_product (o : ℕ) (u v : ℂ) :
    (Real.sqrt 2*comp o u)*(Real.sqrt 2*comp o v) =
      (parity o (u*conj v) (u*v)).re := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  by_cases ho : o=0
  · simp [comp,parity,ho,Complex.mul_re,Complex.add_re]
    calc
      _ = (Real.sqrt 2)^2*(u.re*v.re) := by ring
      _ = _ := by rw [hs]; ring
  · simp [comp,parity,ho,Complex.mul_re,Complex.sub_re]
    calc
      _ = (Real.sqrt 2)^2*(u.im*v.im) := by ring
      _ = _ := by rw [hs]; ring

private theorem parity_add (o : ℕ) (a b c d : ℂ) :
    parity o (a+b) (c+d)=parity o a c+parity o b d := by
  by_cases h : o=0 <;> simp [parity,h] <;> ring

theorem mode_mass_point (o a b x y : ℕ) (z : ℂ) :
    ev z (realMode o a b)*ev z (realMode o x y) =
      (parity o (mode a b z * conj (mode x y z))
        (mode a b z * conj (mode y x z))).re := by
  rw [ev_mode,ev_mode,comp_product,mode_swap x y]
  simp

theorem mode_energy_point (o a b x y : ℕ) (z : ℂ) :
    ev z (MvPolynomial.pderiv 0 (realMode o a b)) *
      ev z (MvPolynomial.pderiv 0 (realMode o x y)) +
    ev z (MvPolynomial.pderiv 1 (realMode o a b)) *
      ev z (MvPolynomial.pderiv 1 (realMode o x y)) =
      (parity o
        (dx a b z*conj (dx x y z)+dy a b z*conj (dy x y z))
        (dx a b z*conj (dx y x z)+dy a b z*conj (dy y x z))).re := by
  rw [ev_partial_x,ev_partial_x,ev_partial_y,ev_partial_y,comp_product,comp_product,
    dx_swap x y,dy_swap x y]
  simp [parity_add]

private theorem intOnDisk {f : ℂ → ℂ} (hf : Continuous f) (c R : ℝ) :
    IntegrableOn f (Metric.ball (c:ℂ) R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall (c:ℂ) R)).mono_set
    Metric.ball_subset_closedBall

private theorem integralParity (o : ℕ) (c R : ℝ) (f g : ℂ → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ z in Metric.ball (c:ℂ) R,(parity o (f z) (g z)).re) =
      (parity o (∫ z in Metric.ball (c:ℂ) R,f z)
        (∫ z in Metric.ball (c:ℂ) R,g z)).re := by
  have h1 := intOnDisk hf c R
  have h2 := intOnDisk hg c R
  by_cases ho : o=0
  · simp only [parity,ho,ite_true]
    have h := integral_re (h1.add h2)
    simp_rw [Pi.add_apply] at h
    rw [integral_add h1 h2] at h
    simpa only [RCLike.re_eq_complex_re] using h
  · simp only [parity,ho,ite_false]
    have h := integral_re (h1.sub h2)
    simp_rw [Pi.sub_apply] at h
    rw [integral_sub h1 h2] at h
    simpa only [RCLike.re_eq_complex_re] using h

/-- Every even/odd real polynomial mass element is the real part of
the corresponding actual parity integral. -/
theorem real_mass (c R : ℝ) (o a b x y : ℕ) :
    mass c R (realMode o a b) (realMode o x y) = scale *
      (parity o (massPair (c/Trial.q) (R/Trial.q) a b x y)
        (massPair (c/Trial.q) (R/Trial.q) a b y x)).re := by
  rw [massApply]
  simp_rw [mode_mass_point]
  rw [integralParity]
  · rfl
  · unfold mode; fun_prop
  · unfold mode; fun_prop

theorem real_energy (c R : ℝ) (o a b x y : ℕ) :
    energy c R (realMode o a b) (realMode o x y) = scale *
      (parity o (energyPair (c/Trial.q) (R/Trial.q) a b x y)
        (energyPair (c/Trial.q) (R/Trial.q) a b y x)).re := by
  rw [energyApply]
  simp_rw [mode_energy_point]
  rw [integralParity]
  · rfl
  · unfold dx dy dz db; fun_prop
  · unfold dx dy dz db; fun_prop

private theorem raw_scaled (s : Cell) (hv : Valid s) (a b x y : ℕ) :
    rawPhysical s a b x y = (scale:ℂ) *
      (((4*(s.k:ℝ):ℝ):ℂ) *
        (massPair 0 1 a b x y-massPair (cCenter s) (bigRadius s) a b x y) -
      ((1-((s.l:ℝ)/100000)^2:ℝ):ℂ) *
        (energyPair 0 1 a b x y-energyPair (cCenter s) (littleRadius s) a b x y)) := by
  unfold rawPhysical scale
  rw [energy_scale s hv]
  push_cast
  ring

/-- Exact physical lower cell form. Both moving-hole enclosing disks use
the archive's true natural radius, not a separately rounded formula. -/
theorem real_lower (s : Cell) (hv : Valid s) (o i j : ℕ) (ho : o≤1)
    (hi : i<dim s.k o) (hj : j<dim s.k o) :
    EccentricPolya.Analytic.lower mass energy s
      (realMode o (mon s.k o i).1 (mon s.k o i).2)
      (realMode o (mon s.k o j).1 (mon s.k o j).2) =
      ((((gramRow s o i)[j]'(by simpa [gramRow] using hj)).p:ℝ)-
        (((gramRow s o i)[j]'(by simpa [gramRow] using hj)).n:ℝ)) := by
  have h := row_exact s hv o i j ho hi hj
  have hl := hv.2.2.2.1
  have hsub : s.b≤2*s.l+s.a := by
    have h := hv.2.2.2.2.2.1
    omega
  have hb : s.a≤2*s.h+s.b := by omega
  have hc : ((s.a:ℝ)+s.b)/Trial.q=cCenter s := by unfold cCenter; push_cast; rfl
  have hbig : (2*(s.h:ℝ)+s.b-s.a)/Trial.q=bigRadius s := by
    unfold bigRadius; push_cast [Nat.cast_sub hb]; rfl
  have hsmall : (2*(s.l:ℝ)+s.a-s.b)/Trial.q=littleRadius s := by
    unfold littleRadius; push_cast [Nat.cast_sub hsub]; rfl
  unfold EccentricPolya.Analytic.lower
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [real_mass,real_mass,real_energy,real_energy]
  simp only [zero_div,show (200000:ℝ)/(Trial.q:ℝ)=1 by norm_num [Trial.q],hc,hbig,hsmall]
  unfold parityPhysical at h
  generalize hm : mon s.k o i = ab at *
  generalize hn : mon s.k o j = xy at *
  rcases ab with ⟨a,b⟩
  rcases xy with ⟨x,y⟩
  dsimp at h ⊢
  rw [raw_scaled s hv,raw_scaled s hv] at h
  have hre := congrArg Complex.re h
  by_cases h0 : o=0
  · simp only [h0,parity,ite_true,Complex.mul_re,Complex.add_re,Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,zero_mul,mul_zero,sub_zero,add_zero] at hre ⊢
    ring_nf at hre ⊢
    exact hre
  · simp only [h0,parity,ite_false,Complex.mul_re,Complex.add_re,Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,zero_mul,mul_zero,sub_zero,add_zero] at hre ⊢
    ring_nf at hre ⊢
    exact hre

end EccentricPolya.StripReal
#print axioms EccentricPolya.StripReal.peval_mul
#print axioms EccentricPolya.StripReal.peval_mode
#print axioms EccentricPolya.StripReal.ev_mode
#print axioms EccentricPolya.StripReal.ev_partial_x
#print axioms EccentricPolya.StripReal.ev_partial_y
#print axioms EccentricPolya.StripReal.comp_product
#print axioms EccentricPolya.StripReal.mode_mass_point
#print axioms EccentricPolya.StripReal.mode_energy_point
#print axioms EccentricPolya.StripReal.real_mass
#print axioms EccentricPolya.StripReal.real_energy
#print axioms EccentricPolya.StripReal.real_lower
