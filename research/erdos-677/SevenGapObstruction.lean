import research.«erdos-677».SevenResidueCertificate

/-
A same-gap modular obstruction for the actual length-seven block LCM.
The two polynomial inputs share the gap d. Free choices of two residues
would lose this information and would not justify these cuts.
-/
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Erdos677

/-- Block products respect congruence of the start, at every length. -/
theorem blockProduct_mod_congr (k q n m : Nat) (h : n % q = m % q) :
    blockProduct k n % q = blockProduct k m % q := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change (blockProduct k n * (n + 1 + k)) % q =
        (blockProduct k m * (m + 1 + k)) % q
      have ht : (n + 1 + k) % q = (m + 1 + k) % q := by
        rw [Nat.add_mod (n + 1) k q, Nat.add_mod (m + 1) k q,
          Nat.add_mod n 1 q, Nat.add_mod m 1 q, h]
      rw [Nat.mul_mod (blockProduct k n) (n + 1 + k) q,
        Nat.mul_mod (blockProduct k m) (m + 1 + k) q, ih, ht]

private theorem scalar_mod_congr (a q x y : Nat) (h : x % q = y % q) :
    (a * x) % q = (a * y) % q := by
  rw [Nat.mul_mod a x q, Nat.mul_mod a y q, h]

/-- Exact equations transfer to the same-gap polynomial at reduced inputs. -/
theorem seven_ratio_gap_mod {a b n d : Nat}
    (heq : a * blockProduct 7 (n + d) = b * blockProduct 7 n) (q : Nat) :
    (a * blockProduct 7 (n % q + d % q)) % q =
      (b * blockProduct 7 (n % q)) % q := by
  have hleft := blockProduct_mod_congr 7 q (n + d) (n % q + d % q)
    (Nat.add_mod n d q)
  have hright := blockProduct_mod_congr 7 q n (n % q)
    (Nat.mod_mod n q).symm
  exact (scalar_mod_congr a q _ _ hleft).symm.trans
    ((congrArg (fun x => x % q) heq).trans (scalar_mod_congr b q _ _ hright))

/-- No start residue solves this ratio equation with this fixed gap residue. -/
abbrev sevenGapRootFree (p d : Nat) (i : Fin 22) : Prop :=
  ∀ r : Fin p,
    ((sevenRatioPair i).1 * blockProduct 7 (r.val + d)) % p ≠
      ((sevenRatioPair i).2 * blockProduct 7 r.val) % p

/-- Small kernel certificate: 17 handles seventeen ratios; 19 handles the five left. -/
theorem seven_gap_17_19_certificate :
    ∀ i : Fin 22,
      (sevenGapRootFree 17 8 i ∧ sevenGapRootFree 17 9 i) ∨
      (sevenGapRootFree 19 7 i ∧ sevenGapRootFree 19 12 i) := by
  decide

/-- The extra prime 23 closes the single ratio left for gap eight. -/
theorem seven_gap_eight_certificate :
    ∀ i : Fin 22,
      sevenGapRootFree 17 8 i ∨ sevenGapRootFree 19 8 i ∨
        sevenGapRootFree 23 8 i := by
  decide

/-- A root-free gap residue excludes the corresponding unbounded product equation. -/
theorem seven_gap_root_obstruction {p e n d : Nat} {i : Fin 22}
    (hp : 0 < p) (hgap : d % p = e) (hfree : sevenGapRootFree p e i) :
    (sevenRatioPair i).1 * blockProduct 7 (n + d) ≠
      (sevenRatioPair i).2 * blockProduct 7 n := by
  intro heq
  have hmod := seven_ratio_gap_mod heq p
  rw [hgap] at hmod
  exact hfree ⟨n % p, Nat.mod_lt _ hp⟩ hmod

/-- Same-gap arithmetic cuts actual LCM collisions, uniformly in the start n. -/
theorem seven_gap_prime_cut (n d : Nat)
    (h17 : d % 17 = 8 ∨ d % 17 = 9)
    (h19 : d % 19 = 7 ∨ d % 19 = 12) :
    blockLcm 7 n ≠ blockLcm 7 (n + d) := by
  have hd : 0 < d := by omega
  intro heq
  obtain ⟨i, hi⟩ := seven_collision_ratio (by omega : n < n + d) heq
  rcases seven_gap_17_19_certificate i with h | h
  · rcases h17 with he | he
    · exact seven_gap_root_obstruction (by decide : 0 < 17) he h.1 hi
    · exact seven_gap_root_obstruction (by decide : 0 < 17) he h.2 hi
  · rcases h19 with he | he
    · exact seven_gap_root_obstruction (by decide : 0 < 19) he h.1 hi
    · exact seven_gap_root_obstruction (by decide : 0 < 19) he h.2 hi

/-- Four entire gap classes are excluded, with no upper bound on either block start. -/
theorem seven_gap_mod323_cut (n d : Nat)
    (hgap : d % 323 = 26 ∨ d % 323 = 145 ∨
      d % 323 = 178 ∨ d % 323 = 297) :
    blockLcm 7 n ≠ blockLcm 7 (n + d) := by
  apply seven_gap_prime_cut n d <;> omega

/-- The same all-input cut stated directly for two ordered block starts. -/
theorem seven_two_start_mod323_cut {n m : Nat} (hnm : n < m)
    (hgap : (m - n) % 323 = 26 ∨ (m - n) % 323 = 145 ∨
      (m - n) % 323 = 178 ∨ (m - n) % 323 = 297) :
    blockLcm 7 n ≠ blockLcm 7 m := by
  have he : m = n + (m - n) := by omega
  rw [he]
  exact seven_gap_mod323_cut n (m - n) hgap

/-- Coupling the same gap at three primes excludes the class eight modulo 7429. -/
theorem seven_gap_three_prime_cut (n d : Nat)
    (h17 : d % 17 = 8) (h19 : d % 19 = 8) (h23 : d % 23 = 8) :
    blockLcm 7 n ≠ blockLcm 7 (n + d) := by
  have hd : 0 < d := by omega
  intro heq
  obtain ⟨i, hi⟩ := seven_collision_ratio (by omega : n < n + d) heq
  rcases seven_gap_eight_certificate i with h | h | h
  · exact seven_gap_root_obstruction (by decide : 0 < 17) h17 h hi
  · exact seven_gap_root_obstruction (by decide : 0 < 19) h19 h hi
  · exact seven_gap_root_obstruction (by decide : 0 < 23) h23 h hi

/-- An additional infinite gap family, including gap eight. -/
theorem seven_gap_mod7429_cut (n d : Nat) (hgap : d % 7429 = 8) :
    blockLcm 7 n ≠ blockLcm 7 (n + d) := by
  apply seven_gap_three_prime_cut n d <;> omega


/-- Retain the actual correction ratio while reducing an LCM collision. -/
theorem seven_collision_ratio_with_correction {n m : Nat} (hnm : n < m)
    (heq : blockLcm 7 n = blockLcm 7 m) :
    ∃ i : Fin 22,
      (sevenRatioPair i).1 * blockCorrection 7 m =
        (sevenRatioPair i).2 * blockCorrection 7 n ∧
      (sevenRatioPair i).1 * blockProduct 7 m =
        (sevenRatioPair i).2 * blockProduct 7 n := by
  have hlt := correction_lt_of_collision (by decide : 0 < 7) hnm heq
  rw [seven_correction_lookup, seven_correction_lookup] at hlt
  obtain ⟨i, hi⟩ := seven_finite_ratio_cover
    ⟨n % 60, Nat.mod_lt _ (by decide)⟩
    ⟨m % 60, Nat.mod_lt _ (by decide)⟩ hlt
  have hratio :
      (sevenRatioPair i).1 * blockCorrection 7 m =
        (sevenRatioPair i).2 * blockCorrection 7 n := by
    rw [seven_correction_lookup, seven_correction_lookup]
    exact hi
  refine ⟨i, hratio, ?_⟩
  rw [product_eq_lcm_mul_correction, product_eq_lcm_mul_correction, ← heq]
  calc
    (sevenRatioPair i).1 * (blockLcm 7 n * blockCorrection 7 m) =
      blockLcm 7 n * ((sevenRatioPair i).1 * blockCorrection 7 m) := by ac_rfl
    _ = blockLcm 7 n * ((sevenRatioPair i).2 * blockCorrection 7 n) := by rw [hratio]
    _ = (sevenRatioPair i).2 * (blockLcm 7 n * blockCorrection 7 n) := by ac_rfl

/-- Equal carries modulo 4, 3, or 5 remove the corresponding prime from the ratio. -/
theorem seven_carry_ratio_certificate :
    ∀ r s : Fin 60, ∀ i : Fin 22,
      (sevenRatioPair i).1 * sevenCorrectionValue s.val =
        (sevenRatioPair i).2 * sevenCorrectionValue r.val →
      (r.val % 4 = s.val % 4 →
        (sevenRatioPair i).1 % 2 ≠ 0 ∧ (sevenRatioPair i).2 % 2 ≠ 0) ∧
      (r.val % 3 = s.val % 3 →
        (sevenRatioPair i).1 % 3 ≠ 0 ∧ (sevenRatioPair i).2 % 3 ≠ 0) ∧
      (r.val % 5 = s.val % 5 →
        (sevenRatioPair i).1 % 5 ≠ 0 ∧ (sevenRatioPair i).2 % 5 ≠ 0) := by
  decide

/-- One prime excludes the ratio subsets left by these three carry constraints. -/
theorem seven_gap_carry17_certificate :
    ∀ i : Fin 22,
      (((sevenRatioPair i).1 % 2 ≠ 0 ∧ (sevenRatioPair i).2 % 2 ≠ 0) →
        sevenGapRootFree 17 8 i ∧ sevenGapRootFree 17 9 i) ∧
      ((((sevenRatioPair i).1 % 3 ≠ 0 ∧ (sevenRatioPair i).2 % 3 ≠ 0) ∨
        ((sevenRatioPair i).1 % 5 ≠ 0 ∧ (sevenRatioPair i).2 % 5 ≠ 0)) →
        sevenGapRootFree 17 7 i ∧ sevenGapRootFree 17 10 i) := by
  decide

/-- Carry constraints are transported from the actual starts to their actual ratio. -/
theorem seven_collision_carry_ratios {n m : Nat} (hnm : n < m)
    (heq : blockLcm 7 n = blockLcm 7 m) :
    ∃ i : Fin 22,
      (sevenRatioPair i).1 * blockProduct 7 m =
        (sevenRatioPair i).2 * blockProduct 7 n ∧
      (n % 4 = m % 4 →
        (sevenRatioPair i).1 % 2 ≠ 0 ∧ (sevenRatioPair i).2 % 2 ≠ 0) ∧
      (n % 3 = m % 3 →
        (sevenRatioPair i).1 % 3 ≠ 0 ∧ (sevenRatioPair i).2 % 3 ≠ 0) ∧
      (n % 5 = m % 5 →
        (sevenRatioPair i).1 % 5 ≠ 0 ∧ (sevenRatioPair i).2 % 5 ≠ 0) := by
  obtain ⟨i, hratio, hp⟩ := seven_collision_ratio_with_correction hnm heq
  rw [seven_correction_lookup, seven_correction_lookup] at hratio
  have hc := seven_carry_ratio_certificate
    ⟨n % 60, Nat.mod_lt _ (by decide)⟩
    ⟨m % 60, Nat.mod_lt _ (by decide)⟩ i hratio
  refine ⟨i, hp, ?_, ?_, ?_⟩
  · intro h
    apply hc.1
    change (n % 60) % 4 = (m % 60) % 4
    omega
  · intro h
    apply hc.2.1
    change (n % 60) % 3 = (m % 60) % 3
    omega
  · intro h
    apply hc.2.2
    change (n % 60) % 5 = (m % 60) % 5
    omega

/-- Actual correction carries plus a same-gap root obstruction exclude infinite families. -/
theorem seven_gap_carry17_cut (n d : Nat)
    (hgap :
      (d % 4 = 0 ∧ (d % 17 = 8 ∨ d % 17 = 9)) ∨
      ((d % 3 = 0 ∨ d % 5 = 0) ∧ (d % 17 = 7 ∨ d % 17 = 10))) :
    blockLcm 7 n ≠ blockLcm 7 (n + d) := by
  have hd : 0 < d := by omega
  intro heq
  obtain ⟨i, hp, h4, h3, h5⟩ :=
    seven_collision_carry_ratios (by omega : n < n + d) heq
  have hc := seven_gap_carry17_certificate i
  rcases hgap with ⟨h4d, h17⟩ | ⟨h35d, h17⟩
  · have hf := hc.1 (h4 (by omega))
    rcases h17 with h | h
    · exact seven_gap_root_obstruction (by decide : 0 < 17) h hf.1 hp
    · exact seven_gap_root_obstruction (by decide : 0 < 17) h hf.2 hp
  · have h35 :
        ((sevenRatioPair i).1 % 3 ≠ 0 ∧ (sevenRatioPair i).2 % 3 ≠ 0) ∨
        ((sevenRatioPair i).1 % 5 ≠ 0 ∧ (sevenRatioPair i).2 % 5 ≠ 0) := by
      rcases h35d with h | h
      · exact Or.inl (h3 (by omega))
      · exact Or.inr (h5 (by omega))
    have hf := hc.2 h35
    rcases h17 with h | h
    · exact seven_gap_root_obstruction (by decide : 0 < 17) h hf.1 hp
    · exact seven_gap_root_obstruction (by decide : 0 < 17) h hf.2 hp

/-- In particular, every gap congruent to eight or sixty modulo 68 is excluded. -/
theorem seven_gap_mod68_cut (n d : Nat)
    (hgap : d % 68 = 8 ∨ d % 68 = 60) :
    blockLcm 7 n ≠ blockLcm 7 (n + d) := by
  apply seven_gap_carry17_cut n d
  exact Or.inl (by omega)

/-- Passing every displayed modular test is only necessary, even for disjoint blocks. -/
theorem seven_modular_pass_control :
    178621 + 7 ≤ 178628 ∧
      (4 * blockProduct 7 178628) % 17 = (15 * blockProduct 7 178621) % 17 ∧
      (4 * blockProduct 7 178628) % 19 = (15 * blockProduct 7 178621) % 19 ∧
      (4 * blockProduct 7 178628) % 23 = (15 * blockProduct 7 178621) % 23 ∧
      blockLcm 7 178621 ≠ blockLcm 7 178628 := by
  decide

/-- In particular, disjoint seven-term blocks separated by gap eight never collide. -/
theorem seven_gap_eight_cut (n : Nat) :
    blockLcm 7 n ≠ blockLcm 7 (n + 8) :=
  seven_gap_mod68_cut n 8 (by decide)

/-- The new modular conditions correctly leave the known gap-one equality alive. -/
theorem seven_gap_overlap_control :
    blockLcm 7 27 = blockLcm 7 28 ∧
      ¬ sevenGapRootFree 17 1 ⟨1, by decide⟩ ∧
      ¬ sevenGapRootFree 19 1 ⟨1, by decide⟩ ∧
      ¬ sevenGapRootFree 23 1 ⟨1, by decide⟩ := by
  decide

end Erdos677

#print axioms Erdos677.blockProduct_mod_congr
#print axioms Erdos677.seven_ratio_gap_mod
#print axioms Erdos677.seven_gap_17_19_certificate
#print axioms Erdos677.seven_gap_eight_certificate
#print axioms Erdos677.seven_gap_root_obstruction
#print axioms Erdos677.seven_gap_prime_cut
#print axioms Erdos677.seven_gap_mod323_cut
#print axioms Erdos677.seven_two_start_mod323_cut
#print axioms Erdos677.seven_gap_three_prime_cut
#print axioms Erdos677.seven_gap_mod7429_cut
#print axioms Erdos677.seven_gap_eight_cut
#print axioms Erdos677.seven_gap_overlap_control

#print axioms Erdos677.seven_collision_ratio_with_correction
#print axioms Erdos677.seven_carry_ratio_certificate
#print axioms Erdos677.seven_gap_carry17_certificate
#print axioms Erdos677.seven_collision_carry_ratios
#print axioms Erdos677.seven_gap_carry17_cut
#print axioms Erdos677.seven_gap_mod68_cut
#print axioms Erdos677.seven_modular_pass_control
