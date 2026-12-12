import Mathlib.Tactic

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
  rcases hd with rfl | rfl | rfl | rfl <;>
    unfold hitCount <;> congr 1 <;> ext j <;>
    simp only [Finset.mem_filter] <;> omega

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
end Erdos677Seven
