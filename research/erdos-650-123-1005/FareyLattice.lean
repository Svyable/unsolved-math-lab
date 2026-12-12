import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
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

/-- The primitive lattice fibre indexed by h in Wang–Xie–Zhao, §3. -/
def wxzFibre (n a b p q h : ℤ) : Set (ℤ × ℤ) :=
  {z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 ≤ n ∧ z.1.gcd z.2 = 1 ∧
    a*z.2 < b*z.1 ∧ (b-1)*z.1 < (a+1)*z.2 ∧ q*z.1-p*z.2 = h}

/-- Integer slice parameter j, with the interval inequalities cleared of denominators. -/
def wxzIndices (n a b p q s h : ℤ) : Set ℤ :=
  {j | let y := s*h+q*j
       0 < y ∧ y ≤ n ∧ h.gcd j = 1 ∧
       (q*a-p*b)*y < b*h ∧ (b-1)*h < (q*a-p*b+p+q)*y}

theorem wxzSlice_gcd (p q r s x y : ℤ) (hdet : q*r-p*s = 1) :
    x.gcd y = (q*x-p*y).gcd (r*y-s*x) := by
  apply Nat.dvd_antisymm
  · apply Int.dvd_gcd
    exact (wxzSlice_commonDivisor p q r s x y ↑(x.gcd y) hdet).mp
      ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩ |>.1
    exact (wxzSlice_commonDivisor p q r s x y ↑(x.gcd y) hdet).mp
      ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩ |>.2
  · apply Int.dvd_gcd
    exact (wxzSlice_commonDivisor p q r s x y ↑((q*x-p*y).gcd (r*y-s*x)) hdet).mpr
      ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩ |>.1
    exact (wxzSlice_commonDivisor p q r s x y ↑((q*x-p*y).gcd (r*y-s*x)) hdet).mpr
      ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩ |>.2

noncomputable def wxzFibreEquiv (n a b p q r s h : ℤ) (hq : 0 < q)
    (ha : 0 ≤ a) (hab : a+1 ≤ b-1) (hdet : q*r-p*s = 1) :
    wxzFibre n a b p q h ≃ wxzIndices n a b p q s h := by
  let E := Classical.choose (wxzSliceEquiv p q r s hdet)
  have ⟨he,hi⟩ := Classical.choose_spec (wxzSliceEquiv p q r s hdet)
  change (∀ x y, E (x,y) = wxzSlice p q r s x y) at he
  change (∀ h j, E.symm (h,j) = wxzUnslice p q r s h j) at hi
  have hforward (z : ℤ × ℤ) (hp : z ∈ wxzFibre n a b p q h) :
      r*z.2-s*z.1 ∈ wxzIndices n a b p q s h := by
    rcases z with ⟨x,y⟩
    obtain ⟨hx,hxy,hyn,hg,hl,hu,hh⟩ := hp
    let j := r*y-s*x
    have he' : E (x,y) = (h,j) := by rw [he]; simp [wxzSlice,hh,j]
    have hy : s*h+q*j = y := by
      have hv := congrArg Prod.snd (E.symm_apply_apply (x,y))
      rw [he',hi] at hv
      exact hv
    change 0 < s*h+q*j ∧ s*h+q*j ≤ n ∧ h.gcd j = 1 ∧ _
    rw [hy]
    have hwin := (wxzSlice_window a b p q x y hq).mp ⟨hl,hu⟩
    have hg' := wxzSlice_gcd p q r s x y hdet
    change x.gcd y = (q*x-p*y).gcd j at hg'
    rw [hh] at hwin hg'
    exact ⟨hx.trans hxy,hyn,hg'.symm.trans hg,hwin⟩
  have hback (j : ℤ) (hj : j ∈ wxzIndices n a b p q s h) :
      E.symm (h,j) ∈ wxzFibre n a b p q h := by
    let z := E.symm (h,j)
    have hz : z = (r*h+p*j,s*h+q*j) := hi h j
    have he' : E z = (h,j) := E.apply_symm_apply _
    have he'' : wxzSlice p q r s z.1 z.2 = (h,j) := by
      rw [← he z.1 z.2, Prod.mk.eta, he']
    have hh : q*z.1-p*z.2 = h := congrArg Prod.fst he''
    have hj' : r*z.2-s*z.1 = j := congrArg Prod.snd he''
    obtain ⟨hy,hyn,hg,hl,hu⟩ := hj
    change 0 < s*h+q*j at hy
    change s*h+q*j ≤ n at hyn
    change (q*a-p*b)*(s*h+q*j) < b*h at hl
    change (b-1)*h < (q*a-p*b+p+q)*(s*h+q*j) at hu
    have hz2 : z.2 = s*h+q*j := congrArg Prod.snd hz
    rw [← hz2] at hy hyn hl hu
    have hw : a*z.2 < b*z.1 ∧ (b-1)*z.1 < (a+1)*z.2 :=
      (wxzSlice_window a b p q z.1 z.2 hq).mpr (by rw [hh]; exact ⟨hl,hu⟩)
    have hb : 0 < b := by omega
    have hx : 0 < z.1 := by
      have hnon := mul_nonneg ha hy.le
      exact pos_of_mul_pos_right (hnon.trans_lt hw.1) hb.le
    have hxy : z.1 < z.2 := by
      by_contra! h
      have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ b-1 by omega)
      have h₂ := mul_le_mul_of_nonneg_right hab hy.le
      exact (not_lt_of_ge (h₂.trans h₁)) hw.2
    have hg' := wxzSlice_gcd p q r s z.1 z.2 hdet
    rw [hh,hj'] at hg'
    exact ⟨hx,hxy,hyn,hg'.trans hg,hw.1,hw.2,hh⟩
  refine ⟨fun z => ⟨r*z.val.2-s*z.val.1, hforward z.val z.property⟩,
    fun j => ⟨E.symm (h,j.val), hback j.val j.property⟩, ?_, ?_⟩
  · rintro ⟨⟨x,y⟩,hp⟩
    apply Subtype.ext
    change E.symm (h, r*y-s*x) = (x,y)
    have hh : q*x-p*y = h := hp.2.2.2.2.2.2
    have he' : E (x,y) = (h, r*y-s*x) := by rw [he,wxzSlice,hh]
    rw [← he', E.symm_apply_apply]
  · rintro ⟨j,hj⟩
    apply Subtype.ext
    change r*(E.symm (h,j)).2-s*(E.symm (h,j)).1 = j
    have hv : wxzSlice p q r s (E.symm (h,j)).1 (E.symm (h,j)).2 = (h,j) := by
      rw [← he, Prod.mk.eta, E.apply_symm_apply]
    exact congrArg Prod.snd hv

theorem wxzFibre_ncard (n a b p q r s h : ℤ) (hq : 0 < q)
    (ha : 0 ≤ a) (hab : a+1 ≤ b-1) (hdet : q*r-p*s = 1) :
    (wxzFibre n a b p q h).ncard = (wxzIndices n a b p q s h).ncard :=
  Set.ncard_congr' (wxzFibreEquiv n a b p q r s h hq ha hab hdet)

theorem wxzZeroSlice_ncard_le_one (n a b p q s : ℤ) (hq : 0 < q) :
    (wxzIndices n a b p q s 0).ncard ≤ 1 := by
  have hs : wxzIndices n a b p q s 0 ⊆ ({1} : Set ℤ) := by
    intro j hj
    obtain ⟨hy,_,hg,_⟩ := hj
    change 0 < s*0+q*j at hy
    simp at hy
    have hp : 0 < j := pos_of_mul_pos_right hy hq.le
    change (0 : ℤ).gcd j = 1 at hg
    simp only [Int.gcd_zero_left] at hg
    have hz : (j.natAbs : ℤ) = j := Int.natAbs_of_nonneg hp.le
    rw [hg] at hz
    simpa using hz.symm
  simpa using Set.ncard_le_ncard hs


open scoped BigOperators

/-- Reduced pairs representing the open window, before partitioning by h. -/
def wxzWindowPoints (n a b : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter fun z =>
    z.1 < z.2 ∧ z.1.gcd z.2 = 1 ∧
    a*z.2 < b*z.1 ∧ (b-1)*z.1 < (a+1)*z.2

theorem wxzWindow_card_eq_sum_slice (n a b p q r s : ℤ) (hq : 0 < q)
    (ha : 0 ≤ a) (hab : a+1 ≤ b-1) (hdet : q*r-p*s = 1) :
    (wxzWindowPoints n a b).card =
      ∑ h ∈ (wxzWindowPoints n a b).image (fun z => q*z.1-p*z.2),
        (wxzIndices n a b p q s h).ncard := by
  classical
  let W := wxzWindowPoints n a b
  let f : ℤ × ℤ → ℤ := fun z => q*z.1-p*z.2
  change W.card = ∑ h ∈ W.image f, (wxzIndices n a b p q s h).ncard
  rw [Finset.card_eq_sum_card_fiberwise (f := f)
    (s := W) (t := W.image f) (fun z hz => Finset.mem_image_of_mem f hz)]
  apply Finset.sum_congr rfl
  intro h _
  rw [← wxzFibre_ncard n a b p q r s h hq ha hab hdet, ← Set.ncard_coe_finset]
  congr 1
  ext z
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    W, wxzWindowPoints, wxzFibre, Set.mem_ofPred_eq, f]
  constructor
  · rintro ⟨⟨⟨⟨hx,_⟩,⟨_,hy⟩⟩, hxy,hg,hl,hu⟩,hh⟩
    exact ⟨by omega,hxy,hy,hg,hl,hu,hh⟩
  · rintro ⟨hx,hxy,hy,hg,hl,hu,hh⟩
    exact ⟨⟨⟨⟨by omega,by omega⟩,⟨by omega,hy⟩⟩,hxy,hg,hl,hu⟩,hh⟩

end Erdos1005
#print axioms Erdos1005.wxzSliceEquiv
#print axioms Erdos1005.wxzSlice_commonDivisor
#print axioms Erdos1005.wxzSlice_window

#print axioms Erdos1005.wxzSlice_gcd
#print axioms Erdos1005.wxzFibre_ncard
#print axioms Erdos1005.wxzZeroSlice_ncard_le_one


#print axioms Erdos1005.wxzWindow_card_eq_sum_slice
