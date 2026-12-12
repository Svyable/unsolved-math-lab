import research.«erdos-677».BlockLcm

/-
Exact product/LCM correction for seven consecutive positive integers.
Core Lean only. The periodic correction is classical; this module certifies
its all-input bridge to the existing blockLcm, not a length-seven resolution.
-/
set_option warningAsError true

namespace Erdos677

private theorem coprime_lcm {a b : Nat} (h : Nat.Coprime a b) :
    Nat.lcm a b = a*b := by
  rw [Nat.lcm_eq_mul_div, h.gcd_eq_one, Nat.div_one]

/-- Gcd distributes over lcm; derived from coprime factorization in Lean core. -/
theorem gcd_lcm (a b c : Nat) :
    Nat.gcd (Nat.lcm a b) c = Nat.lcm (Nat.gcd a c) (Nat.gcd b c) := by
  obtain ⟨A,B,hAB,ha,hb⟩ := Nat.exists_coprime a b
  obtain ⟨G,C,hGC,hg,hc⟩ := Nat.exists_coprime (Nat.gcd a b) c
  let h := Nat.gcd (Nat.gcd a b) c
  have ha' : a = (A*G)*h := by rw [ha,hg]; exact (Nat.mul_assoc ..).symm
  have hb' : b = (B*G)*h := by rw [hb,hg]; exact (Nat.mul_assoc ..).symm
  have hc' : c = C*h := hc
  have hl : Nat.lcm (A*G) (B*G) = (A*B)*G := by
    rw [Nat.lcm_mul_right, coprime_lcm hAB]
  have hga : Nat.gcd (A*G) C = Nat.gcd A C := hGC.gcd_mul_right_cancel A
  have hgb : Nat.gcd (B*G) C = Nat.gcd B C := hGC.gcd_mul_right_cancel B
  have hgAB : Nat.gcd ((A*B)*G) C = Nat.gcd (A*B) C :=
    hGC.gcd_mul_right_cancel (A*B)
  have hpair : Nat.Coprime (Nat.gcd A C) (Nat.gcd B C) := by
    simpa [Nat.gcd_comm] using hAB.gcd_both C C
  rw [ha',hb',hc',Nat.lcm_mul_right,Nat.gcd_mul_right,hl,hgAB,
    hAB.mul_gcd C,Nat.gcd_mul_right,Nat.gcd_mul_right,hga,hgb,
    Nat.lcm_mul_right,coprime_lcm hpair]

private theorem gcd_foldl_congr {α : Type} (xs : List α)
    (f g : α → Nat) (c d : Nat) :
    ∀ a b, Nat.gcd a c = Nat.gcd b d →
    (∀ i ∈ xs, Nat.gcd (f i) c = Nat.gcd (g i) d) →
    Nat.gcd (xs.foldl (fun acc i => Nat.lcm acc (f i)) a) c =
      Nat.gcd (xs.foldl (fun acc i => Nat.lcm acc (g i)) b) d := by
  induction xs with
  | nil => intro a b hab _; exact hab
  | cons i xs ih =>
      intro a b hab h
      simp only [List.foldl_cons]
      apply ih
      · rw [gcd_lcm,gcd_lcm,hab,h i (by simp)]
      · intro j hj; exact h j (by simp [hj])

private theorem gcd_pair_gap (n i j : Nat) (hij : i ≤ j) :
    Nat.gcd (n+1+i) (n+1+j) = Nat.gcd (n+1+i) (j-i) := by
  have he : n+1+j = (j-i)+(n+1+i) := by omega
  rw [he,Nat.gcd_add_self_right]

private theorem gcd_pair_period (n Q i j : Nat) (hij : i ≤ j)
    (hd : j-i ∣ Q) :
    Nat.gcd (n+Q+1+i) (n+Q+1+j) = Nat.gcd (n+1+i) (n+1+j) := by
  rw [gcd_pair_gap (n+Q) i j hij,gcd_pair_gap n i j hij]
  have he : n+Q+1+i = (n+1+i)+Q := by omega
  rw [he]
  exact Nat.gcd_add_right_left_of_dvd (n+1+i) hd

/-- Incremental overlap factors only see pairwise differences within the block. -/
theorem increment_period (k n Q : Nat)
    (hQ : ∀ d, 0 < d → d ≤ k → d ∣ Q) :
    Nat.gcd (blockLcm k (n+Q)) (n+Q+1+k) =
      Nat.gcd (blockLcm k n) (n+1+k) := by
  unfold blockLcm
  apply gcd_foldl_congr
  · simp
  · intro i hi
    have hik := List.mem_range.mp hi
    exact gcd_pair_period n Q i k (by omega) (hQ _ (by omega) (by omega))

def blockProduct : Nat → Nat → Nat
  | 0,_ => 1
  | k+1,n => blockProduct k n * (n+1+k)

/-- Product of the successive gcd overlap factors. -/
def blockCorrection : Nat → Nat → Nat
  | 0,_ => 1
  | k+1,n => blockCorrection k n * Nat.gcd (blockLcm k n) (n+1+k)

theorem blockLcm_succ (k n : Nat) :
    blockLcm (k+1) n = Nat.lcm (blockLcm k n) (n+1+k) := by
  unfold blockLcm
  rw [List.range_succ,List.foldl_append]
  rfl

/-- Exact all-input correction law, with no rational division or nonzero premise. -/
theorem product_eq_lcm_mul_correction (k n : Nat) :
    blockProduct k n = blockLcm k n * blockCorrection k n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [blockProduct,blockCorrection,blockLcm_succ,ih]
      calc
        blockLcm k n * blockCorrection k n * (n+1+k) =
            (blockLcm k n * (n+1+k))*blockCorrection k n := by ac_rfl
        _ = (Nat.lcm (blockLcm k n) (n+1+k) *
            Nat.gcd (blockLcm k n) (n+1+k))*blockCorrection k n := by
          rw [Nat.lcm_mul_gcd]
        _ = _ := by ac_rfl

/-- Any common multiple of the positive within-block differences is a period. -/
theorem correction_period (k n Q : Nat)
    (hQ : ∀ d, 0 < d → d < k → d ∣ Q) :
    blockCorrection k (n+Q) = blockCorrection k n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [blockCorrection,blockCorrection,
        ih (fun d hd hdk => hQ d hd (by omega)),
        increment_period k n Q (fun d hd hdk => hQ d hd (by omega))]

private theorem divides60 {d : Nat} (hd : 0 < d) (hd' : d < 7) : d ∣ 60 := by
  have h : d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- The length-seven correction has period 60, at every natural start. -/
theorem correction_seven_period (n : Nat) :
    blockCorrection 7 (n+60) = blockCorrection 7 n :=
  correction_period 7 n 60 (fun _ => divides60)

private theorem correction_seven_add_mul (n t : Nat) :
    blockCorrection 7 (n+60*t) = blockCorrection 7 n := by
  induction t with
  | zero => simp
  | succ t ih =>
      have he : n+60*(t+1) = (n+60*t)+60 := by omega
      rw [he,correction_seven_period,ih]

/-- Exact residue reduction, including the start n=0. -/
theorem correction_seven_mod (n : Nat) :
    blockCorrection 7 n = blockCorrection 7 (n%60) := by
  have he : n = n%60+60*(n/60) := by omega
  conv => lhs; rw [he]
  exact correction_seven_add_mul _ _

private theorem product_pos (k n : Nat) : 0 < blockProduct k n := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih (by omega)

private theorem product_mono (k : Nat) {n m : Nat} (hnm : n ≤ m) :
    blockProduct k n ≤ blockProduct k m := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.mul_le_mul ih (by omega)

/-- Positive-length block products strictly increase with the start. -/
theorem product_strict {k n m : Nat} (hk : 0 < k) (hnm : n < m) :
    blockProduct k n < blockProduct k m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  change blockProduct k n * (n+1+k) < blockProduct k m * (m+1+k)
  exact Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left (by omega) (product_pos k n))
    (Nat.mul_le_mul_right _ (product_mono k (by omega : n ≤ m)))

/-- Equal block LCMs force strictly increasing corrections at any positive length. -/
theorem correction_lt_of_collision {k n m : Nat} (hk : 0 < k) (hnm : n < m)
    (heq : blockLcm k n = blockLcm k m) :
    blockCorrection k n < blockCorrection k m := by
  have hp := product_strict hk hnm
  rw [product_eq_lcm_mul_correction,product_eq_lcm_mul_correction,heq] at hp
  exact Nat.lt_of_mul_lt_mul_left hp

/-- A checked residue inequality excludes the entire unbounded pair of residue classes. -/
theorem seven_residue_cut {n m : Nat} (hnm : n < m)
    (hres : blockCorrection 7 (m%60) ≤ blockCorrection 7 (n%60)) :
    blockLcm 7 n ≠ blockLcm 7 m := by
  intro heq
  have hlt := correction_lt_of_collision (by decide : 0<7) hnm heq
  rw [correction_seven_mod n,correction_seven_mod m] at hlt
  omega

/-- In particular, equal residues modulo 60 never collide. -/
theorem seven_aligned_cut {n m : Nat} (hnm : n < m) (hres : n%60=m%60) :
    blockLcm 7 n ≠ blockLcm 7 m := by
  apply seven_residue_cut hnm
  rw [hres]
  exact Nat.le_refl _

end Erdos677

#print axioms Erdos677.gcd_lcm
#print axioms Erdos677.product_eq_lcm_mul_correction
#print axioms Erdos677.correction_period
#print axioms Erdos677.correction_seven_period
#print axioms Erdos677.correction_seven_mod
#print axioms Erdos677.seven_residue_cut
#print axioms Erdos677.seven_aligned_cut
