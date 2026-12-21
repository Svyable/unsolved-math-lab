import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact polynomial moment certificates for the unit disk minus a disk of
radius r centered at (d,0). All integrals in the formulas are divided by π.
The analytic identification with the Neumann min-max problem is external. -/
namespace EccentricPolya

def A (r : ℝ) := 1 - r^2

structure Hole (r d : ℝ) : Prop where
  pos : 0 < r
  small : r < 1
  inside : d^2 ≤ (1-r)^2

variable {r d : ℝ}

theorem areaPos (h : Hole r d) : 0 < A r := by
  unfold A
  nlinarith [h.pos, h.small]

theorem block {p q s : ℝ} (hp : 0 < p) (hd : 0 < p*s-q^2)
    (x y : ℝ) (hn : x ≠ 0 ∨ y ≠ 0) :
    0 < p*x^2 + 2*q*x*y + s*y^2 := by
  by_cases hy : y = 0
  · subst y
    have hx : x ≠ 0 := hn.resolve_right (by simp)
    simpa using mul_pos hp (sq_pos_of_ne_zero hx)
  apply pos_of_mul_pos_right _ hp.le
  calc
    0 < (p*x+q*y)^2 + (p*s-q^2)*y^2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero hy))
    _ = p * (p*x^2 + 2*q*x*y + s*y^2) := by ring

/-- The worst of the two endpoint determinants may switch at r = 1/2. -/
theorem oddDet (h : Hole r d) :
    0 < (A r)^2*(1+2*r^2) + (1-4*r^2)*(2+r^2)*d^2 := by
  have ha := areaPos h
  have h1 : 0 < 1-r := sub_pos.mpr h.small
  have hu : 0 ≤ r*(1-r) := mul_nonneg h.pos.le h1.le
  have hv : 0 ≤ 1-r*(1-r) := by nlinarith [sq_nonneg (r-1)]
  by_cases hg : 0 ≤ 1-4*r^2
  · positivity
  calc
    0 < (1-r)^2*(3+2*(r*(1-r))*(1-r*(1-r))) := by positivity
    _ = (A r)^2*(1+2*r^2) + (1-4*r^2)*(2+r^2)*(1-r)^2 := by unfold A; ring
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact (mul_le_mul_of_nonpos_left h.inside
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hg) (by positivity)))

def oddMass24 (r d b c : ℝ) :=
  6*(1-r^4)*b^2 - 12*r^4*d*b*c + (1-r^6-6*r^4*d^2)*c^2

def oddEnergy2 (r d b c : ℝ) :=
  2*A r*b^2 - 4*r^2*d*b*c + (1-r^4-2*r^2*d^2)*c^2

/-- Strict index-three budget on the entire span of y and xy. -/
theorem oddCertificate (h : Hole r d) (b c : ℝ) (hn : b ≠ 0 ∨ c ≠ 0) :
    A r * oddEnergy2 r d b c < oddMass24 r d b c := by
  have ha := areaPos h
  have hr := h.pos
  have det : 0 < (4*A r*(1+2*r^2))*(r^2*(A r+2*(1-4*r^2)*d^2))
      - (2*r^2*(1-4*r^2)*d)^2 := by
    calc
      0 < 4*r^2*((A r)^2*(1+2*r^2)+(1-4*r^2)*(2+r^2)*d^2) :=
        mul_pos (by positivity) (oddDet h)
      _ = _ := by unfold A; ring
  have hb := block (by positivity) det b c hn
  unfold oddEnergy2 oddMass24
  -- The comparison block discards a nonnegative diagonal remainder.
  have extra : 0 ≤ 2*r^4*A r*c^2 := by positivity
  unfold A at hb extra ⊢
  linarith only [hb, extra]


def evenMass8 (r d a x : ℝ) :=
  8*A r*a^2 - 16*r^2*d*a*x + (2*(1-r^4)-8*r^2*d^2)*x^2

/-- Strict index-two budget on the entire span of 1 and x. -/
theorem evenCertificate (h : Hole r d) (a x : ℝ) (hn : a ≠ 0 ∨ x ≠ 0) :
    (A r)^2*x^2 < evenMass8 r d a x := by
  have ha := areaPos h
  have hr := h.pos
  have hs : 0 < 1-r := sub_pos.mpr h.small
  have det : 0 < 8*A r*(2*(1-r^4)-8*r^2*d^2-(A r)^2) - (-8*r^2*d)^2 := by
    calc
      0 < 8*(1-r)^2*(1+2*r*(1-r)^2+4*r^3+3*r^4) := by positivity
      _ = 8*((A r)^2*(1+3*r^2)-8*r^2*(1-r)^2) := by unfold A; ring
      _ ≤ 8*((A r)^2*(1+3*r^2)-8*r^2*d^2) := by
        linarith only [mul_le_mul_of_nonneg_left h.inside (sq_nonneg r)]
      _ = _ := by unfold A; ring
  have hb := block (by positivity) det a x hn
  unfold evenMass8
  linarith only [hb]

/-- Index one, restricted to constants and the transverse coordinate. -/
theorem transverseCertificate (h : Hole r d) (a b : ℝ) (hn : a ≠ 0 ∨ b ≠ 0) :
    (A r)^2*b^2 < 4*A r*a^2 + (1-r^4)*b^2 := by
  have ha := areaPos h
  have hr := h.pos
  have hp : 0 < 4*A r*a^2 + 2*r^2*A r*b^2 := by
    rcases hn with h1 | h2
    · exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sq_pos_of_ne_zero h1)) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by positivity) (sq_pos_of_ne_zero h2))
  unfold A at hp ⊢
  linarith only [hp]

/-- For u = a + x X + b Y + c XY, compare twice the normalized
energy times area coefficient with 24 times the normalized mass. -/
theorem fourModeCertificate (h : Hole r d) (a x b c : ℝ)
    (hn : (a ≠ 0 ∨ x ≠ 0) ∨ (b ≠ 0 ∨ c ≠ 0)) :
    A r * (2*A r*x^2 + oddEnergy2 r d b c) <
      3*evenMass8 r d a x + oddMass24 r d b c := by
  by_cases he : a ≠ 0 ∨ x ≠ 0
  · have he' := evenCertificate h a x he
    have ho : A r * oddEnergy2 r d b c ≤ oddMass24 r d b c := by
      by_cases hz : b ≠ 0 ∨ c ≠ 0
      · exact (oddCertificate h b c hz).le
      · simp at hz
        simp [oddEnergy2, oddMass24, hz.1, hz.2]
    linarith only [he', ho, mul_nonneg (sq_nonneg (A r)) (sq_nonneg x)]
  · have ho := oddCertificate h b c (hn.resolve_left he)
    simp at he
    simpa [evenMass8, he.1, he.2] using ho


/-- Disk of radius R centered at (z,0). The two functionals encode the
isotropic second moments and the mixed fourth moment of the centered disk. -/
def diskMass24 (R z a x b c : ℝ) :=
  24*R^2*(a+x*z)^2 + 6*R^4*(x^2+(b+c*z)^2) + R^6*c^2

def diskEnergy2 (R z x b c : ℝ) :=
  2*R^2*(x^2+(b+c*z)^2) + R^4*c^2

def trial (r d k a x b c : ℝ) : Prop :=
  3*A r*(diskEnergy2 1 0 x b c - diskEnergy2 r d x b c) <
    k*(diskMass24 1 0 a x b c - diskMass24 r d a x b c)

/-- Simultaneous strict budgets on the nested spaces (1,Y), (1,Y,X),
(1,Y,X,XY). The definition of trial uses disk subtraction directly. -/
theorem nestedTrials (h : Hole r d) :
    (∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 → trial r d 1 a 0 b 0) ∧
    (∀ a x b : ℝ, (a ≠ 0 ∨ x ≠ 0) ∨ b ≠ 0 → trial r d 2 a x b 0) ∧
    (∀ a x b c : ℝ, (a ≠ 0 ∨ x ≠ 0) ∨ (b ≠ 0 ∨ c ≠ 0) →
      trial r d 3 a x b c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b hn
    have ht := transverseCertificate h a b hn
    unfold trial diskEnergy2 diskMass24
    unfold A at ht ⊢
    linarith only [ht]
  · intro a x b hn
    have ha := areaPos h
    have hb : 0 ≤ (1-r^4)*b^2 := by
      have hr : 0 ≤ 1-r^4 := by
        unfold A at ha
        linarith only [mul_nonneg ha.le (show (0:ℝ) ≤ 1+r^2 by positivity)]
      exact mul_nonneg hr (sq_nonneg b)
    have ht : (A r)^2*b^2 ≤ (1-r^4)*b^2 := by
      by_cases hz : b = 0
      · simp [hz]
      · simpa using (transverseCertificate h 0 b (Or.inr hz)).le
    unfold trial diskEnergy2 diskMass24
    by_cases he : a ≠ 0 ∨ x ≠ 0
    · have hx := evenCertificate h a x he
      unfold evenMass8 at hx
      unfold A at ht hx ⊢
      linarith only [hx, ht, hb]
    · have hz := hn.resolve_left he
      have hy := transverseCertificate h 0 b (Or.inr hz)
      simp at he
      rw [he.1, he.2]
      unfold A at hy ⊢
      linarith only [hy, hb]
  · intro a x b c hn
    have ht := fourModeCertificate h a x b c hn
    unfold evenMass8 oddMass24 oddEnergy2 at ht
    unfold trial diskEnergy2 diskMass24
    unfold A at ht ⊢
    linarith only [ht]


/-- Concavity in squared displacement reduces an entire interval to its endpoints. -/
theorem endpoints (u v w t T : ℝ) (hw : 0 ≤ w) (ht : 0 ≤ t) (hle : t ≤ T)
    (h0 : 0 < u) (hT : 0 < u + v*T - w*T^2) : 0 < u + v*t - w*t^2 := by
  have rem := mul_nonneg (mul_nonneg hw ht) (sub_nonneg.mpr hle)
  by_cases hs : 0 ≤ v-w*T
  · linarith only [rem, h0, mul_nonneg hs ht]
  · linarith only [rem, hT, mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (sub_nonneg.mpr hle)]

def pivot (r d : ℝ) :=
  (A r)^2*(5*r^2+3)*(7*r^4+4*r^2+1) +
  (2*r^2-148*r^4-142*r^6)*d^2 - (120*r^4+72*r^2)*(d^2)^2

theorem pivotPos (h : Hole r d) : 0 < pivot r d := by
  have hr := h.pos
  have hs : 0 < 1-r := sub_pos.mpr h.small
  have ha := areaPos h
  unfold pivot
  apply endpoints _ _ _ _ _ (by positivity) (sq_nonneg d) h.inside (by positivity)
  calc
    0 < (1-r)^2*(3*(1-r)^8 + 30*r*(1-r)^7 + 76*r^2*(1-r)^6 +
      172*r^3*(1-r)^5 + 278*r^4*(1-r)^4 + 352*r^5*(1-r)^3 +
      328*r^6*(1-r)^2 + 192*r^7*(1-r) + 96*r^8) := by positivity
    _ = _ := by unfold A; ring

def det3 (p q s u v w : ℝ) := p*s*w + 2*q*u*v - p*v^2 - s*u^2 - w*q^2

theorem block3 {p q s u v w : ℝ} (hp : 0 < p) (hm : 0 < p*s-q^2)
    (hd : 0 < det3 p q s u v w) (a x z : ℝ) (hn : a ≠ 0 ∨ x ≠ 0 ∨ z ≠ 0) :
    0 < p*a^2 + 2*q*a*x + s*x^2 + 2*u*a*z + 2*v*x*z + w*z^2 := by
  by_cases hx : x ≠ 0 ∨ z ≠ 0
  · have h2 : 0 < (p*s-q^2)*(p*w-u^2)-(p*v-q*u)^2 := by
      have hh := mul_pos hp hd
      unfold det3 at hh
      linarith only [hh]
    have hb := block hm h2 x z hx
    apply pos_of_mul_pos_right _ hp.le
    linarith only [hb, sq_nonneg (p*a+q*x+u*z)]
  · have ha := hn.resolve_right hx
    simp at hx
    simpa [hx.1, hx.2] using mul_pos hp (sq_pos_of_ne_zero ha)

def harmonicMass24 (R t a x b c z : ℝ) :=
  diskMass24 R t a x b c + 24*R^2*(2*(a+x*t)*z*t^2+z^2*t^4) +
    6*R^4*(4*x*z*t+4*z^2*t^2) + 4*R^6*z^2

def harmonicEnergy2 (R t x b c z : ℝ) :=
  diskEnergy2 R t x b c + 2*R^2*(4*x*z*t+4*z^2*t^2) + 4*R^4*z^2

set_option maxHeartbeats 2400000 in
theorem harmonicEven (h : Hole r d) (a x z : ℝ) (hn : a ≠ 0 ∨ x ≠ 0 ∨ z ≠ 0) :
    3*A r*(harmonicEnergy2 1 0 x 0 0 z - harmonicEnergy2 r d x 0 0 z) <
    4*(harmonicMass24 1 0 a x 0 0 z - harmonicMass24 r d a x 0 0 z) := by
  have ha := areaPos h
  have hr := h.pos
  have hs : 0 < 1-r := sub_pos.mpr h.small
  have hm : 0 < 48*A r*(-48*d^2*r^2-15*r^4+6*r^2+9)-(-48*d*r^2)^2 := by
    calc
      0 < 144*(1-r)^2*(3+2*r+4*r*(1-r)^2+6*r^3+5*r^4) := by positivity
      _ = 144*((A r)^2*(5*r^2+3)-16*r^2*(1-r)^2) := by unfold A; ring
      _ ≤ 144*((A r)^2*(5*r^2+3)-16*r^2*d^2) := by
        linarith only [mul_le_mul_of_nonneg_left h.inside (sq_nonneg r)]
      _ = _ := by unfold A; ring
  have hd : 0 < det3 (48*A r) (-48*d*r^2) (-48*d^2*r^2-15*r^4+6*r^2+9)
      (-48*d^2*r^2) (-48*d^3*r^2-30*d*r^4+6*d*r^2)
      (-48*d^4*r^2-60*d^2*r^4+12*d^2*r^2-14*r^6+6*r^4+6*r^2+2) := by
    calc
      0 < 288*A r*pivot r d := mul_pos (by positivity) (pivotPos h)
      _ = _ := by unfold det3 pivot A; ring
  have hb := block3 (by positivity) hm hd a x z hn
  unfold harmonicEnergy2 harmonicMass24 diskEnergy2 diskMass24
  unfold A at hb ⊢
  linarith only [hb]

theorem harmonicOdd (h : Hole r d) (b c : ℝ) (hn : b ≠ 0 ∨ c ≠ 0) :
    3*A r*oddEnergy2 r d b c < 4*oddMass24 r d b c := by
  have ha := areaPos h
  have hr := h.pos
  have hm : 0 < 2*A r*(1-r^4-2*r^2*d^2)-(-2*r^2*d)^2 := by
    calc
      0 < 2*(1-r)^2*(1+2*r+2*r^3+r^4) := by
        have hs := sub_pos.mpr h.small
        positivity
      _ = 2*((A r)^2*(1+r^2)-2*r^2*(1-r)^2) := by unfold A; ring
      _ ≤ 2*((A r)^2*(1+r^2)-2*r^2*d^2) := by
        linarith only [mul_le_mul_of_nonneg_left h.inside (sq_nonneg r)]
      _ = _ := by unfold A; ring
  have he : 0 < oddEnergy2 r d b c := by
    unfold oddEnergy2
    linarith only [block (by positivity) hm b c hn]
  linarith only [oddCertificate h b c hn, mul_pos ha he]

/- The fifth direction is X²−Y². No centering or choice of sign for d is needed. -/
set_option maxHeartbeats 1200000 in
theorem fiveModeCertificate (h : Hole r d) (a x b c z : ℝ)
    (hn : (a ≠ 0 ∨ x ≠ 0 ∨ z ≠ 0) ∨ (b ≠ 0 ∨ c ≠ 0)) :
    3*A r*(harmonicEnergy2 1 0 x b c z - harmonicEnergy2 r d x b c z) <
    4*(harmonicMass24 1 0 a x b c z - harmonicMass24 r d a x b c z) := by
  by_cases he : a ≠ 0 ∨ x ≠ 0 ∨ z ≠ 0
  · have ha := harmonicEven h a x z he
    have ho : 3*A r*oddEnergy2 r d b c ≤ 4*oddMass24 r d b c := by
      by_cases hz : b ≠ 0 ∨ c ≠ 0
      · exact (harmonicOdd h b c hz).le
      · simp at hz
        simp [oddEnergy2, oddMass24, hz.1, hz.2]
    unfold harmonicEnergy2 harmonicMass24 diskEnergy2 diskMass24 at ha ⊢
    unfold oddEnergy2 oddMass24 at ho
    unfold A at ho ha ⊢
    linarith only [ha,ho]
  · have ho := harmonicOdd h b c (hn.resolve_left he)
    simp at he
    rw [he.1, he.2.1, he.2.2]
    unfold harmonicEnergy2 harmonicMass24 diskEnergy2 diskMass24
    unfold oddEnergy2 oddMass24 at ho
    unfold A at ho ⊢
    linarith only [ho]

end EccentricPolya
#print axioms EccentricPolya.transverseCertificate
#print axioms EccentricPolya.evenCertificate
#print axioms EccentricPolya.oddCertificate
#print axioms EccentricPolya.fourModeCertificate
#print axioms EccentricPolya.nestedTrials
#print axioms EccentricPolya.fiveModeCertificate
