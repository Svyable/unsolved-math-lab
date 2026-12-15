import CubeStability

namespace NovelFreeVariants

/-- Scaled distance strictly less than one sixteenth of H. -/
def cubeClose (H x m : ℤ) : Prop :=
  -H < 16*(4*x-m*H) ∧ 16*(4*x-m*H) < H

def cubeSquareClose (H x s : ℤ) : Prop :=
  -H^2 ≤ 2*((4*x)^2-s*H^2) ∧ 2*((4*x)^2-s*H^2) ≤ H^2

theorem cube_label_square_error (H x m : ℤ)
    (hH : 0 ≤ H) (hx : 0 ≤ x ∧ x ≤ H) (hm : 0 ≤ m ∧ m ≤ 4)
    (hc : cubeClose H x m) :
    cubeSquareClose H x (m^2) := by
  have hm0 := mul_nonneg hm.1 hH
  have hm4 := mul_nonneg (show 0 ≤ 4-m by omega) hH
  have hS0 : 0 ≤ 4*x+m*H := by nlinarith only [hx.1, hm0]
  have hS : 4*x+m*H ≤ 8*H := by nlinarith only [hx.2, hm4]
  have hprod := mul_le_mul_of_nonneg_left hS hH
  have hlo := mul_le_mul_of_nonneg_right (le_of_lt hc.1) hS0
  have hhi := mul_le_mul_of_nonneg_right (le_of_lt hc.2) hS0
  unfold cubeSquareClose
  constructor <;> nlinarith only [hprod, hlo, hhi]

theorem cube_upper_cell (H x : ℤ) (hH : 0 < H) (hx : 0 ≤ x ∧ x ≤ H)
    (hl : 64^3*cubeUpperLoss H x < H^3) :
    ∃ i : ℤ, (i=0 ∨ i=1) ∧ cubeClose H x (1+3*i) ∧
      cubeSquareClose H x (1+15*i) := by
  obtain ⟨i, hi, hc⟩ :
      ∃ i : ℤ, (i=0 ∨ i=1) ∧ cubeClose H x (1+3*i) := by
    rcases cube_upper_loss_proximity H 64 x (le_of_lt hH) hl with he | hi
    · refine ⟨1, Or.inr rfl, ?_⟩
      unfold cubeClose
      constructor <;> nlinarith only [he, hx.2, hH]
    · refine ⟨0, Or.inl rfl, ?_⟩
      unfold cubeClose
      constructor <;> nlinarith only [hi.1, hi.2, hH]
  have hm : 0 ≤ 1+3*i ∧ 1+3*i ≤ 4 := by omega
  have hs := cube_label_square_error H x (1+3*i) (le_of_lt hH) hx hm hc
  refine ⟨i, hi, hc, ?_⟩
  have hid : (1+3*i)^2 = 1+15*i := by
    rcases hi with h | h <;> rw [h] <;> norm_num
  rwa [hid] at hs

theorem cube_lower_cell (H x : ℤ) (hH : 0 < H) (hx : 0 ≤ x ∧ x ≤ H)
    (hl : 64^3*cubeLowerLoss H x < H^3) :
    ∃ i : ℤ, (i=0 ∨ i=1) ∧ cubeClose H x (3*i) ∧
      cubeSquareClose H x (9*i) := by
  obtain ⟨i, hi, hc⟩ :
      ∃ i : ℤ, (i=0 ∨ i=1) ∧ cubeClose H x (3*i) := by
    rcases cube_lower_loss_proximity H 64 x (le_of_lt hH) hl with he | hi
    · refine ⟨0, Or.inl rfl, ?_⟩
      unfold cubeClose
      constructor <;> nlinarith only [he, hx.1, hH]
    · refine ⟨1, Or.inr rfl, ?_⟩
      unfold cubeClose
      constructor <;> nlinarith only [hi.1, hi.2, hH]
  have hm : 0 ≤ 3*i ∧ 3*i ≤ 4 := by omega
  have hs := cube_label_square_error H x (3*i) (le_of_lt hH) hx hm hc
  refine ⟨i, hi, hc, ?_⟩
  have hid : (3*i)^2 = 9*i := by
    rcases hi with h | h <;> rw [h] <;> norm_num
  rwa [hid] at hs

theorem cube_close_label_order (H x y m n : ℤ) (hH : 0 < H)
    (hxy : x ≤ y) (hx : cubeClose H x m) (hy : cubeClose H y n) :
    m ≤ n := by
  by_contra hn
  have hm := mul_nonneg (show 0 ≤ m-n-1 by omega) (le_of_lt hH)
  unfold cubeClose at hx hy
  nlinarith only [hm, hxy, hx.1, hy.2, hH]

/-- The extremal occupancy is forced: two at the first quarter and one at
the right endpoint, versus one at the left endpoint and two at the third
quarter. All closeness claims are exact integer inequalities. -/
theorem cube_extremal_occupancy (H a b c d e f : ℤ)
    (hH : 4 ≤ H)
    (ha : 0 ≤ a ∧ a ≤ H) (hb : 0 ≤ b ∧ b ≤ H) (hc : 0 ≤ c ∧ c ≤ H)
    (hd : 0 ≤ d ∧ d ≤ H) (he : 0 ≤ e ∧ e ≤ H) (hf : 0 ≤ f ∧ f ≤ H)
    (hab : a ≤ b) (hbc : b ≤ c) (hde : d ≤ e) (hef : e ≤ f)
    (hs : a+b+c = d+e+f)
    (hgap : cubeSecondGap a b c d e f = -2)
    (hsmall : 64^3*cubeShapeLoss H a b c d e f < H^3) :
    cubeClose H a 1 ∧ cubeClose H b 1 ∧ cubeClose H c 4 ∧
      cubeClose H d 0 ∧ cubeClose H e 3 ∧ cubeClose H f 3 := by
  have hHp : 0 < H := by omega
  have hLa := cube_upper_loss_nonneg H a ha.2
  have hLb := cube_upper_loss_nonneg H b hb.2
  have hLc := cube_upper_loss_nonneg H c hc.2
  have hLd := cube_lower_loss_nonneg H d hd.1
  have hLe := cube_lower_loss_nonneg H e he.1
  have hLf := cube_lower_loss_nonneg H f hf.1
  unfold cubeShapeLoss at hsmall
  have hsa : 64^3*cubeUpperLoss H a < H^3 := by
    nlinarith only [hsmall, hLb, hLc, hLd, hLe, hLf]
  have hsb : 64^3*cubeUpperLoss H b < H^3 := by
    nlinarith only [hsmall, hLa, hLc, hLd, hLe, hLf]
  have hsc : 64^3*cubeUpperLoss H c < H^3 := by
    nlinarith only [hsmall, hLa, hLb, hLd, hLe, hLf]
  have hsd : 64^3*cubeLowerLoss H d < H^3 := by
    nlinarith only [hsmall, hLa, hLb, hLc, hLe, hLf]
  have hse : 64^3*cubeLowerLoss H e < H^3 := by
    nlinarith only [hsmall, hLa, hLb, hLc, hLd, hLf]
  have hsf : 64^3*cubeLowerLoss H f < H^3 := by
    nlinarith only [hsmall, hLa, hLb, hLc, hLd, hLe]
  obtain ⟨i, hi, hca, hqa⟩ := cube_upper_cell H a hHp ha hsa
  obtain ⟨j, hj, hcb, hqb⟩ := cube_upper_cell H b hHp hb hsb
  obtain ⟨k, hk, hcc, hqc⟩ := cube_upper_cell H c hHp hc hsc
  obtain ⟨l, hl, hcd, hqd⟩ := cube_lower_cell H d hHp hd hsd
  obtain ⟨m, hm, hce, hqe⟩ := cube_lower_cell H e hHp he hse
  obtain ⟨n, hn, hcf, hqf⟩ := cube_lower_cell H f hHp hf hsf
  have hij := cube_close_label_order H a b (1+3*i) (1+3*j) hHp hab hca hcb
  have hjk := cube_close_label_order H b c (1+3*j) (1+3*k) hHp hbc hcb hcc
  have hlm := cube_close_label_order H d e (3*l) (3*m) hHp hde hcd hce
  have hmn := cube_close_label_order H e f (3*m) (3*n) hHp hef hce hcf
  let I : ℤ := i+j+k
  let J : ℤ := l+m+n
  unfold cubeClose at hca hcb hcc hcd hce hcf
  have hflo : -6*H < 16*(3+3*I-3*J)*H := by
    dsimp [I,J]
    nlinarith only [hca.2,hcb.2,hcc.2,hcd.1,hce.1,hcf.1,hs]
  have hfhi : 16*(3+3*I-3*J)*H < 6*H := by
    dsimp [I,J]
    nlinarith only [hca.1,hcb.1,hcc.1,hcd.2,hce.2,hcf.2,hs]
  have hcounts : J=I+1 := by
    by_contra hne
    have hsign : 3+3*I-3*J ≤ -1 ∨ 1 ≤ 3+3*I-3*J := by omega
    rcases hsign with hneg | hpos
    · have ht := mul_nonneg (show 0 ≤ -(3+3*I-3*J)-1 by omega) (le_of_lt hHp)
      nlinarith only [ht,hflo,hHp]
    · have ht := mul_nonneg (show 0 ≤ (3+3*I-3*J)-1 by omega) (le_of_lt hHp)
      nlinarith only [ht,hfhi,hHp]
  unfold cubeSquareClose at hqa hqb hqc hqd hqe hqf
  unfold cubeSecondGap at hgap
  have hqlo : -6*H^2 ≤ 2*(-32-(3+15*I-9*J)*H^2) := by
    dsimp [I,J]
    nlinarith only [hqa.1,hqb.1,hqc.1,hqd.2,hqe.2,hqf.2,hgap]
  have hqhi : 2*(-32-(3+15*I-9*J)*H^2) ≤ 6*H^2 := by
    dsimp [I,J]
    nlinarith only [hqa.2,hqb.2,hqc.2,hqd.1,hqe.1,hqf.1,hgap]
  rw [hcounts] at hqlo hqhi
  have hHsq : 16 ≤ H^2 := by
    have ht := mul_nonneg (show 0 ≤ H-4 by omega) (show 0 ≤ H+4 by omega)
    nlinarith only [ht]
  have hI : I=1 := by
    by_contra hne
    have hsign : I ≤ 0 ∨ 2 ≤ I := by omega
    rcases hsign with hneg | hpos
    · have ht := mul_nonneg (show 0 ≤ -I by omega) (sq_nonneg H)
      nlinarith only [ht,hqhi,hHsq]
    · have ht := mul_nonneg (show 0 ≤ I-2 by omega) (sq_nonneg H)
      nlinarith only [ht,hqlo,hHsq]
  have hJ : J=2 := by omega
  dsimp [I] at hI
  dsimp [J] at hJ
  have hlabels : i=0 ∧ j=0 ∧ k=1 ∧ l=0 ∧ m=1 ∧ n=1 := by omega
  obtain ⟨hi0,hj0,hk1,hl0,hm1,hn1⟩ := hlabels
  rw [hi0] at hca
  rw [hj0] at hcb
  rw [hk1] at hcc
  rw [hl0] at hcd
  rw [hm1] at hce
  rw [hn1] at hcf
  norm_num at hca hcb hcc hcd hce hcf
  simp only [cubeClose, one_mul, zero_mul, sub_zero]
  exact ⟨hca,hcb,hcc,hcd,hce,hcf⟩

#print axioms cube_label_square_error
#print axioms cube_upper_cell
#print axioms cube_lower_cell
#print axioms cube_close_label_order
#print axioms cube_extremal_occupancy

end NovelFreeVariants
