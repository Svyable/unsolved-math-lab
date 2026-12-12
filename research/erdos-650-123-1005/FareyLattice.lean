import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option warningAsError true

namespace Erdos1005

def wxzSlice (p q r s x y : ℤ) : ℤ × ℤ :=
  (q*x-p*y, r*y-s*x)

def wxzUnslice (p q r s h j : ℤ) : ℤ × ℤ :=
  (r*h+p*j, s*h+q*j)

theorem wxzSliceEquiv (p q r s : ℤ) (hdet : q*r-p*s = 1) :
    ∃ E : (ℤ × ℤ) ≃ (ℤ × ℤ),
      (∀ x y, E (x,y) = wxzSlice p q r s x y) ∧
      (∀ h j, E.symm (h,j) = wxzUnslice p q r s h j) := by
  refine ⟨⟨fun z => wxzSlice p q r s z.1 z.2,
    fun z => wxzUnslice p q r s z.1 z.2, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x,y⟩
    simp only [wxzSlice, wxzUnslice, Prod.mk.injEq]
    constructor
    · calc
        r*(q*x-p*y)+p*(r*y-s*x) = (q*r-p*s)*x := by ring
        _ = x := by simp [hdet]
    · calc
        s*(q*x-p*y)+q*(r*y-s*x) = (q*r-p*s)*y := by ring
        _ = y := by simp [hdet]
  · rintro ⟨h,j⟩
    simp only [wxzSlice, wxzUnslice, Prod.mk.injEq]
    constructor
    · calc
        q*(r*h+p*j)-p*(s*h+q*j) = (q*r-p*s)*h := by ring
        _ = h := by simp [hdet]
    · calc
        r*(s*h+q*j)-s*(r*h+p*j) = (q*r-p*s)*j := by ring
        _ = j := by simp [hdet]
  · intro x y
    rfl
  · intro h j
    rfl

theorem wxzSlice_commonDivisor (p q r s x y d : ℤ) (hdet : q*r-p*s = 1) :
    (d ∣ x ∧ d ∣ y) ↔ (d ∣ q*x-p*y ∧ d ∣ r*y-s*x) := by
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨Int.dvd_sub (dvd_mul_of_dvd_right hx q) (dvd_mul_of_dvd_right hy p),
      Int.dvd_sub (dvd_mul_of_dvd_right hy r) (dvd_mul_of_dvd_right hx s)⟩
  · rintro ⟨hh,hj⟩
    constructor
    · have he : r*(q*x-p*y)+p*(r*y-s*x)=x := by
        calc
          _ = (q*r-p*s)*x := by ring
          _ = x := by simp [hdet]
      rw [← he]
      exact Int.dvd_add (dvd_mul_of_dvd_right hh r) (dvd_mul_of_dvd_right hj p)
    · have he : s*(q*x-p*y)+q*(r*y-s*x)=y := by
        calc
          _ = (q*r-p*s)*y := by ring
          _ = y := by simp [hdet]
      rw [← he]
      exact Int.dvd_add (dvd_mul_of_dvd_right hh s) (dvd_mul_of_dvd_right hj q)

theorem wxzSlice_window (a b p q x y : ℤ) (hq : 0 < q) :
    (a*y < b*x ∧ (b-1)*x < (a+1)*y) ↔
      ((q*a-p*b)*y < b*(q*x-p*y) ∧
        (b-1)*(q*x-p*y) < (q*a-p*b+p+q)*y) := by
  have hl : b*(q*x-p*y) - (q*a-p*b)*y = q*(b*x-a*y) := by ring
  have hr : (q*a-p*b+p+q)*y - (b-1)*(q*x-p*y) =
      q*((a+1)*y-(b-1)*x) := by ring
  apply and_congr
  · calc
      a*y < b*x ↔ 0 < b*x-a*y := sub_pos.symm
      _ ↔ 0 < q*(b*x-a*y) := (mul_pos_iff_of_pos_left hq).symm
      _ ↔ (q*a-p*b)*y < b*(q*x-p*y) := by rw [← hl, sub_pos]
  · calc
      (b-1)*x < (a+1)*y ↔ 0 < (a+1)*y-(b-1)*x := sub_pos.symm
      _ ↔ 0 < q*((a+1)*y-(b-1)*x) := (mul_pos_iff_of_pos_left hq).symm
      _ ↔ (b-1)*(q*x-p*y) < (q*a-p*b+p+q)*y := by rw [← hr, sub_pos]

end Erdos1005
#print axioms Erdos1005.wxzSliceEquiv
#print axioms Erdos1005.wxzSlice_commonDivisor
#print axioms Erdos1005.wxzSlice_window
