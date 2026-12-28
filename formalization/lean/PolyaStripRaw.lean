import PolyaGramMoments
import EccentricPolyaTiles
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Physical complex monomial Gram entries of the archived strip checker

The two partial derivatives below are actual real-coordinate derivatives.
Their Hermitian gradient pairing has exactly the archived factor 2(ax+by)
and saturating exponent subtraction. The already-verified translated
integer moment recurrence therefore gives each actual raw disk form and
both parity combinations, with its own scale. This is not yet the native
finite trial-space realization of the strip positivity certificates.
-/
noncomputable section
set_option maxHeartbeats 8000000
open Set MeasureTheory Complex
open scoped ComplexConjugate
namespace EccentricPolya.StripRaw
open Trial

def mode (a b : ℕ) (z : ℂ) : ℂ := z^a * conj z^b

def dz (a b : ℕ) (z : ℂ) : ℂ := (a:ℂ)*z^(a-1)*conj z^b

def db (a b : ℕ) (z : ℂ) : ℂ := (b:ℂ)*z^a*conj z^(b-1)

def dx (a b : ℕ) (z : ℂ) : ℂ := dz a b z+db a b z

def dy (a b : ℕ) (z : ℂ) : ℂ := I*(dz a b z-db a b z)

/-- The archive's monomials are differentiated along the genuine
horizontal real-coordinate axis. -/
theorem horizontal (a b : ℕ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => mode a b (z+(t:ℂ))) (dx a b z) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ)))
  have h1 := h0.const_add z
  have h2 := h0.const_add (conj z)
  have h := (h1.pow a).mul (h2.pow b)
  convert h using 1
  · ext t
    simp [mode,map_add]
  · simp [dx,dz,db]
    ring

/-- Vertical real-coordinate derivative, including the conjugate sign. -/
theorem vertical (a b : ℕ) (z : ℂ) :
    HasDerivAt (fun t : ℝ => mode a b (z+I*(t:ℂ))) (dy a b z) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ)))
  have h1 := (h0.const_mul I).const_add z
  have h2 := (h0.const_mul (-I)).const_add (conj z)
  have h := (h1.pow a).mul (h2.pow b)
  convert h using 1
  · ext t
    simp [mode,map_add,map_mul,Complex.conj_I]
  · simp [dy,dz,db]
    ring

theorem massPoint (a b x y : ℕ) (z : ℂ) :
    mode a b z * conj (mode x y z) = mode (a+y) (b+x) z := by
  simp [mode,map_mul,map_pow,pow_add]
  ring

private theorem dzProduct (a b x y : ℕ) (z : ℂ) :
    dz a b z*conj (dz x y z) =
      (a:ℂ)*(x:ℂ)*mode (a+y-1) (b+x-1) z := by
  by_cases ha : a=0
  · subst a
    simp [dz]
  by_cases hx : x=0
  · subst x
    simp [dz]
  have h1 : a-1+y=a+y-1 := by omega
  have h2 : b+(x-1)=b+x-1 := by omega
  calc
    _ = (a:ℂ)*(x:ℂ)*(z^(a-1+y)*conj z^(b+(x-1))) := by
      simp [dz,map_mul,map_pow,pow_add]
      ring
    _ = _ := by rw [h1,h2]; rfl

private theorem dbProduct (a b x y : ℕ) (z : ℂ) :
    db a b z*conj (db x y z) =
      (b:ℂ)*(y:ℂ)*mode (a+y-1) (b+x-1) z := by
  by_cases hb : b=0
  · subst b
    simp [db]
  by_cases hy : y=0
  · subst y
    simp [db]
  have h1 : a+(y-1)=a+y-1 := by omega
  have h2 : b-1+x=b+x-1 := by omega
  calc
    _ = (b:ℂ)*(y:ℂ)*(z^(a+(y-1))*conj z^(b-1+x)) := by
      simp [db,map_mul,map_pow,pow_add]
      ring
    _ = _ := by rw [h1,h2]; rfl

private theorem hermitianCancel (u v p q : ℂ) :
    (u+v)*conj (p+q)+(I*(u-v))*conj (I*(p-q)) =
      2*(u*conj p+v*conj q) := by
  have hi : I*conj I=1 := by simp [Complex.conj_I,Complex.I_mul_I]
  simp only [map_add,map_mul,map_sub]
  calc
    _ = (u+v)*(conj p+conj q)+(I*conj I)*((u-v)*(conj p-conj q)) := by ring
    _ = _ := by rw [hi]; ring

/-- True Hermitian gradient product. If an exponent would go negative,
its multiplicative coefficient is exactly zero; no extra premise. -/
theorem energyPoint (a b x y : ℕ) (z : ℂ) :
    dx a b z*conj (dx x y z)+dy a b z*conj (dy x y z) =
      2*((a:ℂ)*x+(b:ℂ)*y)*mode (a+y-1) (b+x-1) z := by
  rw [dx,dx,dy,dy,hermitianCancel,dzProduct,dbProduct]
  ring

def massPair (c R : ℝ) (a b x y : ℕ) : ℂ :=
  ∫ z in Metric.ball (c:ℂ) R, mode a b z*conj (mode x y z)

def energyPair (c R : ℝ) (a b x y : ℕ) : ℂ :=
  ∫ z in Metric.ball (c:ℂ) R,
    dx a b z*conj (dx x y z)+dy a b z*conj (dy x y z)

theorem massPair_exact (c R : ℝ) (a b x y : ℕ) :
    massPair c R a b x y = DiskMoments.moment c R (a+y) (b+x) := by
  simp [massPair,massPoint,DiskMoments.moment,mode]

theorem energyPair_exact (c R : ℝ) (a b x y : ℕ) :
    energyPair c R a b x y =
      2*((a:ℂ)*x+(b:ℂ)*y)*DiskMoments.moment c R (a+y-1) (b+x-1) := by
  simp_rw [energyPair,energyPoint]
  rw [integral_const_mul]
  rfl

def cCenter (s : Cell) : ℝ := (s.a+s.b:ℕ)/ (Trial.q:ℝ)
def bigRadius (s : Cell) : ℝ := (2*s.h+s.b-s.a:ℕ)/(Trial.q:ℝ)
def littleRadius (s : Cell) : ℝ := (2*s.l+s.a-s.b:ℕ)/(Trial.q:ℝ)

def rawPhysical (s : Cell) (a b x y : ℕ) : ℂ :=
  ((Trial.unit:ℂ)/(Real.pi:ℂ)) *
  (((4*s.k*Trial.q*Trial.q:ℕ):ℂ) *
    (massPair 0 1 a b x y - massPair (cCenter s) (bigRadius s) a b x y) -
    ((Trial.q*Trial.q-4*s.l*s.l:ℕ):ℂ) *
    (energyPair 0 1 a b x y - energyPair (cCenter s) (littleRadius s) a b x y))

private theorem momentNormalized (i j c r : ℕ) (hc : 0<c) (hdeg : i+j≤68) :
    (Trial.unit:ℂ)/(Real.pi:ℂ) *
      (DiskMoments.moment 0 1 i j -
        DiskMoments.moment ((c:ℝ)/Trial.q) ((r:ℝ)/Trial.q) i j) =
      ((Trial.moment i j c r).p:ℂ)-((Trial.moment i j c r).n:ℂ) := by
  have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := DiskMoments.checkerMoment i j c r hc hdeg
  calc
    _ = ((Trial.unit:ℂ) * (DiskMoments.moment 0 1 i j -
      DiskMoments.moment ((c:ℝ)/Trial.q) ((r:ℝ)/Trial.q) i j))/(Real.pi:ℂ) := by ring
    _ = _ := by rw [h]; field_simp [hp]

/-- Actual integral identity for the full raw archive entry, including
both distinct inner/outer radii and the gradient coefficient. -/
theorem raw_exact (s : Cell) (a b x y : ℕ) (hc : 0<s.a+s.b)
    (hdeg : a+b+x+y≤68) :
    rawPhysical s a b x y = ((raw s a b x y).p:ℂ)-((raw s a b x y).n:ℂ) := by
  have hM := momentNormalized (a+y) (b+x) (s.a+s.b) (2*s.h+s.b-s.a) hc (by omega)
  have hE := momentNormalized (a+y-1) (b+x-1) (s.a+s.b) (2*s.l+s.a-s.b) hc (by omega)
  unfold rawPhysical
  rw [massPair_exact,massPair_exact,energyPair_exact,energyPair_exact]
  unfold cCenter bigRadius littleRadius
  calc
    _ =
      ((4*s.k*Trial.q*Trial.q:ℕ):ℂ) *
        ((Trial.unit:ℂ)/(Real.pi:ℂ) *
          (DiskMoments.moment 0 1 (a+y) (b+x) -
           DiskMoments.moment (((s.a+s.b:ℕ):ℝ)/Trial.q) (((2*s.h+s.b-s.a:ℕ):ℝ)/Trial.q) (a+y) (b+x))) -
      ((Trial.q*Trial.q-4*s.l*s.l:ℕ):ℂ) * (2*((a:ℂ)*x+(b:ℂ)*y)) *
        ((Trial.unit:ℂ)/(Real.pi:ℂ) *
          (DiskMoments.moment 0 1 (a+y-1) (b+x-1) -
           DiskMoments.moment (((s.a+s.b:ℕ):ℝ)/Trial.q) (((2*s.l+s.a-s.b:ℕ):ℝ)/Trial.q) (a+y-1) (b+x-1)))
      := by ring
    _ = _ := by
      rw [hM,hE]
      unfold raw
      dsimp only
      push_cast
      ring

/-- Every archived basis monomial lies within the exact moment degree
limit, including the larger k=79 radial family. -/
theorem mon_degree (s : Cell) (hv : Valid s) (o i : ℕ) (ho : o≤1)
    (hi : i<dim s.k o) : (mon s.k o i).1+(mon s.k o i).2≤34 := by
  have hk := hv.2.2.2.2.2.2.2
  by_cases h79 : s.k=79
  · simp [dim,mon,h79] at hi ⊢
    omega
  · have hsmall : s.k≤19 := hk.resolve_right h79
    simp [dim,mon,h79] at hi ⊢
    omega

theorem cell_positive_center (s : Cell) (hv : Valid s) : 0<s.a+s.b := by
  have h := hv.2.2.2.1
  omega

def parityPhysical (s : Cell) (o i j : ℕ) : ℂ :=
  let (a,b) := mon s.k o i
  let (x,y) := mon s.k o j
  if o=0 then rawPhysical s a b x y+rawPhysical s a b y x
    else rawPhysical s a b x y-rawPhysical s a b y x

/-- Both parity Gram combinations have the exact archived signed value
for every valid index. -/
theorem parity_exact (s : Cell) (hv : Valid s) (o i j : ℕ) (ho : o≤1)
    (hi : i<dim s.k o) (hj : j<dim s.k o) :
    parityPhysical s o i j = ((gram s o i j).p:ℂ)-((gram s o i j).n:ℂ) := by
  have h1 := mon_degree s hv o i ho hi
  have h2 := mon_degree s hv o j ho hj
  have hc := cell_positive_center s hv
  unfold parityPhysical gram
  generalize hmi : mon s.k o i = ab at *
  generalize hmj : mon s.k o j = xy at *
  rcases ab with ⟨a,b⟩
  rcases xy with ⟨x,y⟩
  dsimp at h1 h2 ⊢
  rw [raw_exact s a b x y hc (by omega),raw_exact s a b y x hc (by omega)]
  by_cases hz : o=0
  · simp [hz]
    push_cast
    ring
  · simp [hz]
    push_cast
    ring

/-- The physical scale is the one used by #217. This checks the natural
subtraction in the energy coefficient against the exact radius ratio. -/
theorem energy_scale (s : Cell) (hv : Valid s) :
    ((Trial.q*Trial.q-4*s.l*s.l:ℕ):ℂ) =
      (Trial.q:ℂ)^2*(1-((s.l:ℂ)/100000)^2) := by
  have hl := hv.2.1
  have hh := hv.2.2.1
  have hsub : 4*s.l*s.l≤Trial.q*Trial.q := by
    have h : s.l ≤ 100000 := by omega
    calc
      4*s.l*s.l ≤ 4*100000*100000 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h
      _ = _ := by norm_num [Trial.q]
  rw [Nat.cast_sub hsub]
  push_cast
  norm_num [Trial.q]
  ring

/-- Gram row compression's equal offsets are algebraically neutral. -/
theorem offset_value (p n off : ℕ) :
    ((p-n+off:ℕ):ℂ)-((n-p+off:ℕ):ℂ)=(p:ℂ)-n := by
  by_cases h : n≤p
  · rw [Nat.sub_eq_zero_of_le h]
    push_cast [Nat.cast_sub h]
    ring
  · have h' : p≤n := by omega
    rw [Nat.sub_eq_zero_of_le h']
    push_cast [Nat.cast_sub h']
    ring

/-- Every valid matrix-cell lookup therefore has the exact physical
parity combination, even after the archive's offset compression. -/
theorem row_exact (s : Cell) (hv : Valid s) (o i j : ℕ) (ho : o≤1)
    (hi : i<dim s.k o) (hj : j<dim s.k o) :
    parityPhysical s o i j =
      (((gramRow s o i)[j]'(by simpa [gramRow] using hj)).p:ℂ)-
      (((gramRow s o i)[j]'(by simpa [gramRow] using hj)).n:ℂ) := by
  rw [parity_exact s hv o i j ho hi hj]
  simp [gramRow,List.getElem_map,List.getElem_range]
  rw [offset_value]

end EccentricPolya.StripRaw
#print axioms EccentricPolya.StripRaw.horizontal
#print axioms EccentricPolya.StripRaw.vertical
#print axioms EccentricPolya.StripRaw.massPoint
#print axioms EccentricPolya.StripRaw.energyPoint
#print axioms EccentricPolya.StripRaw.massPair_exact
#print axioms EccentricPolya.StripRaw.energyPair_exact
#print axioms EccentricPolya.StripRaw.raw_exact
#print axioms EccentricPolya.StripRaw.mon_degree
#print axioms EccentricPolya.StripRaw.cell_positive_center
#print axioms EccentricPolya.StripRaw.parity_exact
#print axioms EccentricPolya.StripRaw.energy_scale
#print axioms EccentricPolya.StripRaw.offset_value
#print axioms EccentricPolya.StripRaw.row_exact
