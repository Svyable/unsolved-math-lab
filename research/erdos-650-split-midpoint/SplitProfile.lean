/- Refinement of the thirteen-element Hall frontier. No interval theorem is assumed.
The split energy family is supplied by the companion Finset bridge. -/
import Init
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace Erdos650Split

def ExcludedProfile (t l m r i j c : Nat) : Prop :=
  (t = 13 ∧ l = 3 ∧ m = 5 ∧ r = 4 ∧ i = 2 ∧ j = 3 ∧ c = 9) ∨
  (t = 12 ∧ l = 3 ∧ m = 6 ∧ r = 3 ∧ i = 2 ∧ j = 4 ∧ c = 8) ∨
  (t = 12 ∧ l = 3 ∧ m = 6 ∧ r = 3 ∧ i = 3 ∧ j = 3 ∧ c = 8) ∨
  (t = 12 ∧ l = 3 ∧ m = 6 ∧ r = 3 ∧ i = 4 ∧ j = 2 ∧ c = 8) ∨
  (t = 13 ∧ l = 3 ∧ m = 6 ∧ r = 3 ∧ i = 2 ∧ j = 4 ∧ c = 8) ∨
  (t = 13 ∧ l = 3 ∧ m = 6 ∧ r = 3 ∧ i = 2 ∧ j = 4 ∧ c = 9) ∨
  (t = 13 ∧ l = 3 ∧ m = 6 ∧ r = 3 ∧ i = 3 ∧ j = 3 ∧ c = 8) ∨
  (t = 13 ∧ l = 3 ∧ m = 6 ∧ r = 3 ∧ i = 3 ∧ j = 3 ∧ c = 9) ∨
  (t = 13 ∧ l = 3 ∧ m = 6 ∧ r = 3 ∧ i = 4 ∧ j = 2 ∧ c = 8) ∨
  (t = 13 ∧ l = 3 ∧ m = 6 ∧ r = 3 ∧ i = 4 ∧ j = 2 ∧ c = 9) ∨
  (t = 12 ∧ l = 3 ∧ m = 7 ∧ r = 2 ∧ i = 4 ∧ j = 3 ∧ c = 6) ∨
  (t = 12 ∧ l = 4 ∧ m = 4 ∧ r = 4 ∧ i = 1 ∧ j = 3 ∧ c = 10) ∨
  (t = 12 ∧ l = 4 ∧ m = 5 ∧ r = 3 ∧ i = 1 ∧ j = 4 ∧ c = 8) ∨
  (t = 13 ∧ l = 4 ∧ m = 5 ∧ r = 3 ∧ i = 3 ∧ j = 2 ∧ c = 9) ∨
  (t = 12 ∧ l = 4 ∧ m = 6 ∧ r = 2 ∧ i = 3 ∧ j = 3 ∧ c = 6) ∨
  (t = 12 ∧ l = 4 ∧ m = 6 ∧ r = 2 ∧ i = 3 ∧ j = 3 ∧ c = 7) ∨
  (t = 12 ∧ l = 5 ∧ m = 3 ∧ r = 4 ∧ i = 1 ∧ j = 2 ∧ c = 11) ∨
  (t = 12 ∧ l = 5 ∧ m = 3 ∧ r = 4 ∧ i = 2 ∧ j = 1 ∧ c = 10) ∨
  (t = 12 ∧ l = 5 ∧ m = 3 ∧ r = 4 ∧ i = 2 ∧ j = 1 ∧ c = 11)

/-- Nineteen previously feasible profiles fail once midpoint fibers are separated.
The two counts a,b count the single-middle-hit strides on either side of the midpoint. -/
theorem nineteen_profiles_excluded (t l m r i j c a b : Nat)
    (hc : a + b = c)
    (hlo : t ≤ j*r + a) (hhi : t ≤ l*i + b)
    (hcost : ∀ q z : Nat,
      2*q*a + 2*z*b ≤ min l r * (l*r-c) +
        q*(q+1)*i + z*(z+1)*(j-(13-t)))
    (hbad : ExcludedProfile t l m r i j c) : False := by
  rcases hbad with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 0 2
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 0 1
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 1 1
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 1 0
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 0 1
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 0 1
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 1 1
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 0 1
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 1 0
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 1 0
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 1 0
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 1 3
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 0 2
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 2 0
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 1 0
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 1 0
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 0 5
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 3 5
    simp [Nat.min_def] at h0
    omega
  · rcases h with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have h0 := hcost 2 4
    simp [Nat.min_def] at h0
    omega

/-- The old pooled q=2 energy bill admits this profile. -/
theorem pooled_energy_boundary :
    13 ≤ 3*7 ∧ 12 ≤ 7*2 ∧ 13 ≤ 12+1 ∧
    12 ≤ (3-1)*7 ∧ 4+3 = 7 ∧ 6 ≤ 3*2 ∧
    2*12 ≤ 3*4+3*2+6 ∧ 12 ≤ 3*4+6 ∧ 12 ≤ 3*2+6 ∧
    4*6 ≤ min 3 2 * (3*2-6) + 6*6 := by decide

/-- A surviving relaxed profile prevents promotion of this reduction to f3(13)=13. -/
theorem symmetric_profile_not_excluded : ¬ ExcludedProfile 13 4 4 4 2 2 10 := by
  unfold ExcludedProfile
  decide

#print axioms nineteen_profiles_excluded
#print axioms pooled_energy_boundary
#print axioms symmetric_profile_not_excluded
end Erdos650Split
