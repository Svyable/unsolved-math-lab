import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq

set_option warningAsError true
namespace Erdos677Seven

/-- Number of hits in the seven consecutive positive integers n+1,...,n+7. -/
def hitCount (n d : ℕ) : ℕ :=
  ((Finset.range 7).filter (fun j => (n+j+1)%d=0)).card

def occ (n : ℕ) : ℕ :=
  2^(hitCount n 2-1 + (hitCount n 4-1)) *
  3^(hitCount n 3-1) * 5^(hitCount n 5-1)

def correction (n : ℕ) : ℕ :=
  12 * (if n%4=0 then 1 else if n%4=2 then 2 else 4) *
  (if n%3=2 then 3 else 1) *
  (if n%5=3 ∨ n%5=4 then 5 else 1)

theorem no_two_hits {n d i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ 7) (hd : 6 < d)
    (hdi : d ∣ n+i) (hdj : d ∣ n+j) : False := by
  have h := Nat.dvd_sub hdj hdi
  have he : n+j-(n+i)=j-i := by omega
  rw [he] at h
  have hle := Nat.le_of_dvd (by omega : 0 < j-i) h
  omega

theorem hit_small (n d : ℕ) (hd : 0 < d) (h7 : d ≤ 7) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ 7 ∧ d ∣ n+i := by
  have hm := Nat.mod_lt n hd
  refine ⟨d-n%d, by omega, by omega, ?_⟩
  have he : n+(d-n%d)=d*(n/d+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    have h := Nat.mod_add_div n d
    omega
  rw [he]
  exact dvd_mul_right _ _

theorem hitCount_mod (n d : ℕ) (hd : d=2 ∨ d=3 ∨ d=4 ∨ d=5) :
    hitCount n d = hitCount (n%60) d := by
  have hd60 : d ∣ 60 := by
    rcases hd with rfl | rfl | rfl | rfl <;> decide
  have hmod : (n%60)%d = n%d := Nat.mod_mod_of_dvd n hd60
  unfold hitCount
  apply congrArg Finset.card
  ext j
  have hval : (n+j+1)%d = (n%60+j+1)%d := by
    simp only [Nat.add_mod, hmod]
  simp only [Finset.mem_filter, hval]

theorem occ_mod (n : ℕ) : occ n = occ (n%60) := by
  unfold occ
  rw [hitCount_mod n 2 (by decide), hitCount_mod n 4 (by decide),
    hitCount_mod n 3 (by decide), hitCount_mod n 5 (by decide)]

theorem correction_mod (n : ℕ) : correction n = correction (n%60) := by
  have h2 : n%60%4=n%4 := by omega
  have h3 : n%60%3=n%3 := by omega
  have h5 : n%60%5=n%5 := by omega
  simp only [correction,h2,h3,h5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_table : ∀ r : Fin 60, occ r.val = correction r.val := by decide

theorem occ_eq_correction (n : ℕ) : occ n = correction n := by
  rw [occ_mod n, correction_mod n]
  exact finite_table ⟨n%60,Nat.mod_lt _ (by decide)⟩

theorem period60 (n : ℕ) : occ (n+60) = occ n := by
  rw [occ_mod (n+60), occ_mod n]
  have h : (n+60)%60=n%60 := by omega
  rw [h]

def blockLCM (n k : ℕ) : ℕ :=
  (List.range k).foldl (fun a j => Nat.lcm a (n+j+1)) 1

/-- Non-target mixed-length controls, never a length-seven collision. -/
theorem mixed_210 : blockLCM 4 3 = 210 ∧ blockLCM 13 2 = 210 := by decide
theorem mixed_420 : blockLCM 0 7 = 420 ∧ blockLCM 3 4 = 420 := by decide

#print axioms no_two_hits
#print axioms hit_small
#print axioms occ_eq_correction
#print axioms period60
#print axioms mixed_210
#print axioms mixed_420
private theorem dvd_fold (n d a : ℕ) (h : d ∣ a) (xs : List ℕ) :
    d ∣ xs.foldl (fun z j => Nat.lcm z (n+j+1)) a := by
  induction xs generalizing a with
  | nil => exact h
  | cons j xs ih =>
    exact ih _ (h.trans (Nat.dvd_lcm_left _ _))

private theorem member_dvd_fold (n a j : ℕ) (xs : List ℕ) (hj : j ∈ xs) :
    n+j+1 ∣ xs.foldl (fun z k => Nat.lcm z (n+k+1)) a := by
  induction xs generalizing a with
  | nil => simp at hj
  | cons k xs ih =>
    rcases List.mem_cons.mp hj with he | ht
    · subst j
      exact dvd_fold n _ _ (Nat.dvd_lcm_right _ _) xs
    · exact ih _ ht

theorem first_dvd_blockLCM (n : ℕ) : n+1 ∣ blockLCM n 7 := by
  simpa [blockLCM] using member_dvd_fold n 1 0 (List.range 7) (by decide)

/-- Certified CRT bridge for moduli coprime to 60. This does not assert
that the two LCM values are equal. -/
theorem large_zero_in_residue (Q r B : ℕ) (hQ : 0 < Q)
    (hc : Nat.Coprime 60 Q) :
    ∃ n, B ≤ n ∧ n%60 = r%60 ∧ Q ∣ blockLCM n 7 := by
  let z := Nat.chineseRemainder hc r (Q-1)
  let n := z.val + 60*Q*B
  refine ⟨n, ?_, ?_, ?_⟩
  · have hb : B ≤ 60*Q*B := by
      simpa using Nat.mul_le_mul_right B (show 1 ≤ 60*Q by omega)
    dsimp [n]
    omega
  · have h := z.property.1
    change z.val % 60 = r % 60 at h
    simpa [n, Nat.add_mod, Nat.mul_mod] using h
  · have hz : (z.val+1)%Q = 0 := by
      have h := Nat.ModEq.add_right 1 z.property.2
      have he : Q-1+1=Q := by omega
      rw [he] at h
      simpa [Nat.ModEq] using h
    have hn : Q ∣ n+1 := by
      apply Nat.dvd_of_mod_eq_zero
      have he : n+1=(z.val+1)+Q*(60*B) := by dsimp [n]; ring
      rw [he, Nat.add_mod, hz]
      simp
    exact hn.trans (first_dvd_blockLCM n)

theorem separated_zero_residues (Q r s B : ℕ) (hQ : 0 < Q)
    (hc : Nat.Coprime 60 Q) :
    ∃ n m, B ≤ n ∧ n+7 ≤ m ∧ n%60 = r%60 ∧ m%60 = s%60 ∧
      Q ∣ blockLCM n 7 ∧ Q ∣ blockLCM m 7 := by
  obtain ⟨n, hn, hr, hqn⟩ := large_zero_in_residue Q r B hQ hc
  obtain ⟨m, hm, hs, hqm⟩ := large_zero_in_residue Q s (n+7) hQ hc
  exact ⟨n, m, hn, hm, hr, hs, hqn, hqm⟩

#print axioms first_dvd_blockLCM
#print axioms large_zero_in_residue
#print axioms separated_zero_residues

end Erdos677Seven
