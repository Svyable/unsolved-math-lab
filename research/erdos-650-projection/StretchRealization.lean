import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Realizing projection profiles as windows of actual multiples

The CRT method has a prime-stride antecedent in Green–Ruzsa, *On the arithmetic
Kakeya conjecture of Katz and Tao*, §4 (doi:10.1007/s10998-018-0270-z).
Here unrestricted strides are made coprime by a factorial dilation, without a
prime-pattern theorem. The open-window check is exact, including its endpoints.
-/

open scoped Filter

namespace Erdos650Stretch

/-- A dilation that turns distinct strides in `[0,D]` into coprime moduli. -/
def stride (D t d : ℕ) : ℕ := D.factorial * (t + d) + 1

theorem stride_coprime {D t a b : ℕ} (ha : a ≤ D) (hb : b ≤ D) (hne : a ≠ b) :
    (stride D t a).Coprime (stride D t b) := by
  suffices key : ∀ {u v : ℕ}, u < v → v ≤ D →
      (stride D t u).Coprime (stride D t v) by
    rcases lt_or_gt_of_ne hne with h | h
    · exact key h hb
    · exact (key h ha).symm
  intro u v huv hv
  apply Classical.byContradiction
  intro hn
  obtain ⟨p, hp, hpu, hpv⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hd := Nat.dvd_sub hpv hpu
  have he : stride D t v - stride D t u = D.factorial * (v - u) := by
    simp only [stride, Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib]
    congr 1
    omega
  rw [he] at hd
  have hfac : p ∣ D.factorial := by
    rcases hp.dvd_mul.mp hd with h | h
    · exact h
    · exact h.trans (Nat.dvd_factorial (by omega) (by omega))
  have hone : p ∣ 1 := by
    have h := Nat.dvd_sub hpu (dvd_mul_of_dvd_left hfac (t + u))
    simpa [stride] using h
  exact hp.not_dvd_one hone

/-- CRT realizes specified first offsets at one strictly positive origin. -/
theorem positive_origin {ι : Type*} (I : Finset ι) (d w : ι → ℕ)
    (hd : ∀ i ∈ I, 0 < d i) (hc : Set.Pairwise (↑I : Set ι) fun i j => (d i).Coprime (d j)) :
    ∃ x : ℕ, 0 < x ∧ ∀ i ∈ I, d i ∣ x + w i := by
  let a : ι → ℕ := fun i => d i - w i % d i
  let z := Nat.chineseRemainderOfFinset a d I (fun i hi => (hd i hi).ne') hc
  let P := ∏ i ∈ I, d i
  have hP : 0 < P := Finset.prod_pos hd
  refine ⟨z.val + P, by omega, ?_⟩
  intro i hi
  have hm : d i ∣ P := Finset.dvd_prod_of_mem d hi
  have he : a i + w i ≡ 0 [MOD d i] := by
    have h := Nat.mod_lt (w i) (hd i hi)
    have hw : w i ≡ w i % d i [MOD d i] := (Nat.mod_modEq ..).symm
    have hae : a i + w i % d i = d i := by dsimp [a]; omega
    calc
      a i + w i ≡ a i + (w i % d i) [MOD d i] := hw.add_left _
      _ ≡ 0 [MOD d i] := by rw [hae]; exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have htotal := ((z.property i hi).add (Nat.modEq_zero_iff_dvd.mpr hm)).add
    (Nat.ModEq.refl (w i))
  exact Nat.modEq_zero_iff_dvd.mp ((by simpa only [add_zero] using htotal :
    z.val + P + w i ≡ a i + w i [MOD d i]).trans he)

/-- The previous and next multiples, not a half-open convention, govern exact hits. -/
theorem open_hits {x w d k : ℤ} {W : ℝ} (hd : 0 < d) (hw : 0 < w)
    (hprev : w ≤ d) (hlast : ((w + (k-1)*d : ℤ) : ℝ) < W)
    (hnext : W ≤ ((w + k*d : ℤ) : ℝ))
    (hdiv : d ∣ x+w) (y : ℤ) :
    (x < y ∧ (y : ℝ) < x+W ∧ d ∣ y) ↔ ∃ j : ℤ, 0 ≤ j ∧ j < k ∧ y = x+w+j*d := by
  constructor
  · rintro ⟨hy₁, hy₂, hdy⟩
    have hsub : d ∣ y-(x+w) := Int.dvd_sub hdy hdiv
    obtain ⟨j, hj⟩ := hsub
    have hy : y = x+w+j*d := by rw [mul_comm j]; omega
    refine ⟨j, ?_, ?_, hy⟩
    · by_contra! hn
      have ht := mul_le_mul_of_nonneg_right (show j ≤ -1 by omega) hd.le
      nlinarith only [hy, hprev, hy₁, ht]
    · by_contra! hn
      have ht := mul_le_mul_of_nonneg_right hn hd.le
      have hyR : (y : ℝ) = ((x+w+j*d : ℤ) : ℝ) := by exact_mod_cast hy
      have htR : ((k*d : ℤ) : ℝ) ≤ ((j*d : ℤ) : ℝ) := by exact_mod_cast ht
      push_cast at hyR hnext htR
      linarith only [hyR, hy₂, hnext, htR]
  · rintro ⟨j, hj₀, hjk, rfl⟩
    have ht := mul_le_mul_of_nonneg_right (show j ≤ k-1 by omega) hd.le
    exact ⟨by nlinarith only [hw, mul_nonneg hj₀ hd.le],
      by
        have htR : ((j*d : ℤ) : ℝ) ≤ (((k-1)*d : ℤ) : ℝ) := by exact_mod_cast ht
        push_cast at htR hlast ⊢
        linarith only [htR, hlast], dvd_add hdiv (dvd_mul_left d j)⟩

/-- One common endpoint simultaneously realizes all prescribed layers.
The offset is allowed to vary by row; the modulus dilation is common. -/
theorem realizes_layers {ι : Type*} (I : Finset ι) (a d : ι → ℕ)
    (D t B k : ℕ) (W : ℝ)
    (hD : ∀ i ∈ I, d i ≤ D) (hinj : Set.InjOn d (↑I : Set ι))
    (hphase : ∀ i ∈ I,
      let w : ℤ := (B + D.factorial * a i : ℕ)
      let s : ℤ := stride D t (d i)
      0 < w ∧ w ≤ s ∧ ((w + ((k : ℤ)-1)*s : ℤ) : ℝ) < W ∧
        W ≤ ((w + (k : ℤ)*s : ℤ) : ℝ)) :
    ∃ x : ℕ, 0 < x ∧ ∀ i ∈ I, ∀ y : ℤ,
      ((x : ℤ) < y ∧ (y : ℝ) < (x : ℝ) + W ∧ (stride D t (d i) : ℤ) ∣ y) ↔
        ∃ j : ℤ, 0 ≤ j ∧ j < k ∧
          y = (x : ℤ) + B + (D.factorial : ℤ) * a i + j * stride D t (d i) := by
  let s := fun i => stride D t (d i)
  let w := fun i => B + D.factorial * a i
  have hs : ∀ i ∈ I, 0 < s i := by intro i _; simp [s, stride]
  obtain ⟨x, hx, horigin⟩ := positive_origin I s w hs (by
    intro i hi j hj hne
    exact stride_coprime (hD i hi) (hD j hj) (fun eq => hne (hinj hi hj eq)))
  refine ⟨x, hx, ?_⟩
  intro i hi y
  obtain ⟨hw, hp, hl, hn⟩ := hphase i hi
  have hd : 0 < (s i : ℤ) := by exact_mod_cast hs i hi
  have hv : (s i : ℤ) ∣ (x : ℤ) + (w i : ℤ) := by exact_mod_cast horigin i hi
  simpa only [s, w, Nat.cast_add, Nat.cast_mul, Int.cast_natCast, ← add_assoc] using
    open_hits hd hw hp hl hn hv y

private theorem eventually_affine_lt {p q a b : ℝ} (h : p < q) :
    ∀ᶠ n : ℕ in Filter.atTop, p * n + a < q * n + b := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((a-b)/(q-p))
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have ht : (a-b)/(q-p) < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have := (div_lt_iff₀ (sub_pos.mpr h)).mp ht
  linarith

/-- Strict phase margins ensure simultaneously that the zeroth and kth
indices lie on opposite sides of the two open-window boundaries. -/
theorem eventually_phase (D a d P Q k : ℕ) (c : ℝ) (hP : 0 < P) (hPQ : P < Q)
    (hl : (P : ℝ) + ((k : ℝ)-1)*Q < c*Q) (hu : c*Q < (P : ℝ) + (k : ℝ)*Q) :
    ∀ᶠ n : ℕ in Filter.atTop,
      let w : ℤ := (D.factorial * (P*n+a) : ℕ)
      let s : ℤ := stride D (Q*n) d
      let W : ℝ := c * (stride D (Q*n) D : ℕ)
      0 < w ∧ w ≤ s ∧ ((w + ((k : ℤ)-1)*s : ℤ) : ℝ) < W ∧
        W ≤ ((w + (k : ℤ)*s : ℤ) : ℝ) := by
  let H : ℝ := D.factorial
  have hH : 0 < H := by dsimp [H]; exact_mod_cast Nat.factorial_pos D
  have hp : (0 : ℝ) < P := by exact_mod_cast hP
  have hpq : (P : ℝ) < Q := by exact_mod_cast hPQ
  have e0 := eventually_affine_lt (a := 0) (b := H*a)
    (mul_pos hH hp : (0 : ℝ) < H*(P : ℝ))
  have e1 := eventually_affine_lt (a := H*a) (b := H*d+1)
    (mul_lt_mul_of_pos_left hpq hH)
  have e2 := eventually_affine_lt
    (a := H*a + ((k : ℝ)-1)*(H*d+1)) (b := c*(H*D+1))
    (mul_lt_mul_of_pos_left hl hH)
  have e3 := eventually_affine_lt
    (a := c*(H*D+1)) (b := H*a + (k : ℝ)*(H*d+1))
    (mul_lt_mul_of_pos_left hu hH)
  filter_upwards [e0,e1,e2,e3] with n h0 h1 h2 h3
  dsimp only
  let w : ℤ := (D.factorial * (P*n+a) : ℕ)
  let s : ℤ := stride D (Q*n) d
  have ew : (w : ℝ) = (H*P)*(n : ℝ)+H*a := by dsimp [w,H]; push_cast; ring
  have es : (s : ℝ) = (H*Q)*(n : ℝ)+(H*d+1) := by dsimp [s,stride,H]; push_cast; ring
  have en : (stride D (Q*n) D : ℝ) = (H*Q)*(n : ℝ)+(H*D+1) := by
    dsimp [stride,H]; push_cast; ring
  change 0 < w ∧ w ≤ s ∧ ((w + ((k : ℤ)-1)*s : ℤ) : ℝ) < _ ∧
    _ ≤ ((w + (k : ℤ)*s : ℤ) : ℝ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (0 : ℝ) < (w : ℝ) by rw [ew]; linarith only [h0])
  · exact_mod_cast (show (w : ℝ) ≤ (s : ℝ) by rw [ew,es]; linarith only [h1])
  · push_cast
    rw [ew,es,en]
    linarith only [h2]
  · push_cast
    rw [ew,es,en]
    linarith only [h3]

private theorem exists_phase (k : ℕ) {c : ℝ} (hkc : (k : ℝ) ≤ c)
    (hck : c < (k : ℝ) + 1) :
    ∃ P Q : ℕ, 0 < P ∧ P < Q ∧
      (P : ℝ) + ((k : ℝ)-1)*Q < c*Q ∧ c*Q < (P : ℝ) + (k : ℝ)*Q := by
  obtain ⟨r, hr0, hr1⟩ := exists_rat_btwn (show c-(k : ℝ) < 1 by linarith)
  have hr : 0 < r := Rat.cast_pos.mp (show (0 : ℝ) < (r : ℝ) by linarith)
  have hn : 0 < r.num := Rat.num_pos.mpr hr
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  let P := r.num.toNat
  have hP : (P : ℤ) = r.num := Int.toNat_of_nonneg hn.le
  have hcast : (P : ℝ) = (r.num : ℝ) := by exact_mod_cast hP
  rw [Rat.cast_def, ← hcast] at hr0 hr1
  have hL := (lt_div_iff₀ hden).mp hr0
  have hU := (div_lt_iff₀ hden).mp hr1
  refine ⟨P, r.den, ?_, ?_, ?_, ?_⟩
  · omega
  · exact_mod_cast (show (P : ℝ) < r.den by linarith)
  · have hh := mul_le_mul_of_nonneg_right hkc hden.le
    nlinarith only [hU, hh]
  · nlinarith only [hL]

/-- Every finite profile of equally long progressions with distinct bounded
steps is realized in a single open cN window. Each layer is an affine image
of the corresponding input projection; there are no extra multiples. -/
theorem realize_open_stretch {ι : Type*} (I : Finset ι) (a d : ι → ℕ) (D k : ℕ)
    (c : ℝ) (hkc : (k : ℝ) ≤ c) (hck : c < (k : ℝ) + 1)
    (hD : ∀ i ∈ I, d i ≤ D) (hinj : Set.InjOn d (↑I : Set ι)) :
    ∃ x N H K B : ℕ, 0 < x ∧ 0 < H ∧
      (∀ i ∈ I, 0 < K+H*d i ∧ K+H*d i ≤ N) ∧
      ∀ i ∈ I, ∀ y : ℤ,
        ((x : ℤ) < y ∧ (y : ℝ) < (x : ℝ) + c*(N : ℝ) ∧
          (↑(K+H*d i) : ℤ) ∣ y) ↔
            ∃ j : ℤ, 0 ≤ j ∧ j < k ∧
              y = (x : ℤ) + B + j*K + H*(a i+j*d i) := by
  obtain ⟨P,Q,hP,hPQ,hl,hu⟩ := exists_phase k hkc hck
  have ev := (Filter.eventually_all_finset I).mpr (fun i _ =>
    eventually_phase D (a i) (d i) P Q k c hP hPQ hl hu)
  obtain ⟨n,hn⟩ := ev.exists
  let H := D.factorial
  let K := H*(Q*n)+1
  let N := stride D (Q*n) D
  let B := H*(P*n)
  have hphase : ∀ i ∈ I,
      let w : ℤ := (B + D.factorial * a i : ℕ)
      let s : ℤ := stride D (Q*n) (d i)
      0 < w ∧ w ≤ s ∧ ((w + ((k : ℤ)-1)*s : ℤ) : ℝ) < c*(N : ℝ) ∧
        c*(N : ℝ) ≤ ((w + (k : ℤ)*s : ℤ) : ℝ) := by
    intro i hi
    simpa only [B,H,N,Nat.mul_add] using hn i hi
  obtain ⟨x,hx,hxall⟩ := realizes_layers I a d D (Q*n) B k (c*(N : ℝ)) hD hinj hphase
  have hs (i : ι) : stride D (Q*n) (d i) = K+H*d i := by simp only [stride,K,H]; ring
  refine ⟨x,N,H,K,B,hx,Nat.factorial_pos D,?_,?_⟩
  · intro i hi
    rw [← hs]
    refine ⟨by simp [stride], ?_⟩
    exact Nat.add_le_add_right (Nat.mul_le_mul_left D.factorial
      (Nat.add_le_add_left (hD i hi) (Q*n))) 1
  · intro i hi y
    have heq (j : ℤ) : (x : ℤ) + B + (D.factorial : ℤ)*a i +
        j*stride D (Q*n) (d i) = (x : ℤ)+B+j*K+H*(a i+j*d i) := by
      rw [hs]
      simp only [H, Nat.cast_add, Nat.cast_mul]
      ring
    have ha := hxall i hi y
    rw [hs] at ha
    constructor
    · intro h
      obtain ⟨j,hj,hjk,hy⟩ := ha.mp h
      exact ⟨j,hj,hjk,hy.trans (by simpa only [hs] using heq j)⟩
    · rintro ⟨j,hj,hjk,hy⟩
      exact ha.mpr ⟨j,hj,hjk,hy.trans (by simpa only [hs] using (heq j).symm)⟩

/-- Realize new rows while preserving one reserved congruence for old rows. -/
theorem positive_origin_preserving {ι : Type*} (I : Finset ι) (d w : ι → ℕ)
    (L x₀ : ℕ) (hL : 0 < L)
    (hd : ∀ i ∈ I, 0 < d i) (hc : Set.Pairwise (↑I : Set ι) fun i j => (d i).Coprime (d j))
    (hLc : ∀ i ∈ I, L.Coprime (d i)) :
    ∃ x : ℕ, 0 < x ∧ x ≡ x₀ [MOD L] ∧ ∀ i ∈ I, d i ∣ x + w i := by
  obtain ⟨z,_,hz⟩ := positive_origin I d w hd hc
  let M := ∏ i ∈ I, d i
  have hM : 0 < M := Finset.prod_pos hd
  let t := Nat.chineseRemainder (Nat.Coprime.prod_right hLc : L.Coprime M) x₀ z
  have hpos : 0 < L*M := Nat.mul_pos hL hM
  have hLm : L ∣ L*M := dvd_mul_right L M
  have hMm : M ∣ L*M := dvd_mul_left M L
  have h₁ := t.property.1.add (Nat.modEq_zero_iff_dvd.mpr hLm)
  have h₂ := t.property.2.add (Nat.modEq_zero_iff_dvd.mpr hMm)
  refine ⟨t.val+L*M,by omega,by simpa only [add_zero] using h₁,?_⟩
  intro i hi
  have hs : t.val+L*M ≡ z [MOD M] := by simpa only [add_zero] using h₂
  exact Nat.modEq_zero_iff_dvd.mp
    (((hs.of_dvd (Finset.dvd_prod_of_mem d hi)).add_right (w i)).trans
      (Nat.modEq_zero_iff_dvd.mpr (hz i hi)))

/-- A reserved congruence preserves every old row, in both directions,
including the real open boundaries after translation. -/
theorem translate_old_hits {d L : ℕ} {x x' y : ℤ} {u W : ℝ}
    (h : x ≡ x' [ZMOD (L : ℤ)]) (hd : d ∣ L) :
    (u < y ∧ (y : ℝ) < u+W ∧ (d : ℤ) ∣ y) ↔
      (u+(x'-x : ℤ) < (y+(x'-x) : ℤ) ∧
        ((y+(x'-x) : ℤ) : ℝ) < u+(x'-x : ℤ)+W ∧ (d : ℤ) ∣ y+(x'-x) ) := by
  have hd' : (d : ℤ) ∣ (L : ℤ) := by exact_mod_cast hd
  have hshift := hd'.trans h.dvd
  push_cast
  constructor
  · rintro ⟨hy, hz, hdy⟩
    exact ⟨by linarith, by linarith, dvd_add hdy hshift⟩
  · rintro ⟨hy, hz, hdy⟩
    have := Int.dvd_sub hdy hshift
    exact ⟨by linarith, by linarith, by simpa only [Int.add_sub_cancel] using this⟩

#print axioms stride_coprime
#print axioms positive_origin
#print axioms open_hits
#print axioms realizes_layers
#print axioms eventually_phase
#print axioms realize_open_stretch
#print axioms positive_origin_preserving
#print axioms translate_old_hits
end Erdos650Stretch
