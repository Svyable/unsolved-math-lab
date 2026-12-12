import AllModulusMoment
set_option warningAsError true

namespace SidonMoment

/-- Integer numerator of the triangular missing-difference defect. -/
def triangleWeight (M : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => (M-d) + triangleWeight M ds

def globalTriangle (A : List Nat) (M : Nat) : Nat :=
  triangleWeight M (globalHoles (presentDifference A) M)

theorem triangleWeight_filter (M H : Nat) (ds : List Nat) :
    (M-H)*(ds.filter (fun d => decide (d ≤ H))).length ≤ triangleWeight M ds := by
  induction ds with
  | nil => simp [triangleWeight]
  | cons d ds ih =>
    by_cases hd : d ≤ H
    · have hw : M-H ≤ M-d := by omega
      simp [List.filter_cons, hd, triangleWeight, Nat.mul_add]
      omega
    · simp [List.filter_cons, hd, triangleWeight]
      omega

theorem globalHoles_cutoff (present : Nat → Bool) (H M : Nat) (h : H ≤ M) :
    (globalHoles present H).length ≤
      ((globalHoles present M).filter (fun d => decide (d ≤ H))).length := by
  have hn : (globalHoles present H).Nodup := by
    unfold globalHoles
    exact List.Pairwise.filter _ List.nodup_range
  apply hn.length_le_of_subset
  intro d hd
  have hd' := List.mem_filter.mp hd
  have hlt := List.mem_range.mp hd'.1
  have hle : d ≤ H := by omega
  apply List.mem_filter.mpr
  refine ⟨?_, by simp [hle]⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), hd'.2⟩

/-- Every genuine hole below H pays at least M-H in triangular weight. -/
theorem actual_triangle_weight (A : List Nat) (H M : Nat) (h : H ≤ M) :
    (M-H)*(globalHoles (presentDifference A) H).length ≤ globalTriangle A M := by
  exact Nat.le_trans
    (Nat.mul_le_mul_left (M-H) (globalHoles_cutoff _ H M h))
    (triangleWeight_filter M H _)

/-- A modest finite margin on the squared moment forces 30% of the
reference square-root scale to be genuine missing distances. -/
theorem actual_hole_gap (A xs : List Nat) (q H N K : Nat)
    (hq : 0 < q) (hH : 0 < H)
    (hn : xs.Nodup) (hp : ∀ x ∈ xs, 0 < x)
    (hm : ∀ x ∈ xs, presentDifference A (q*x) = false)
    (hsize : 49*K ≤ 100*xs.length)
    (hscale : 49*(N*N) ≤ 100*(H*H*K))
    (hmoment : 1200*(q*q*q*squareSum xs) ≤ 103*(N*N)) :
    3*K ≤ 10*(globalHoles (presentDifference A) H).length := by
  let r := (globalHoles (presentDifference A) H).length
  have hlow := lowCount_le_globalHoles (presentDifference A) q H xs hq hn hp hm
  have hb := cutoff_budget q H xs
  have hr := Nat.mul_le_mul_left (H*H) hlow
  change H*H*lowCount q H xs ≤ H*H*r at hr
  have hbudget : H*H*xs.length ≤ q*q*squareSum xs + H*H*r := by omega
  have hqle : 1 ≤ q := hq
  have hc : q*q*squareSum xs ≤ q*q*q*squareSum xs := by
    calc
      q*q*squareSum xs = 1*(q*q*squareSum xs) := by simp
      _ ≤ q*(q*q*squareSum xs) := Nat.mul_le_mul_right _ hqle
      _ = q*q*q*squareSum xs := by ac_rfl
  have hcost : 588*(q*q*squareSum xs) ≤ 103*(H*H*K) := by omega
  have hs : 49*(H*H*K) ≤ 100*(H*H*xs.length) := by
    calc
      49*(H*H*K) = (H*H)*(49*K) := by ac_rfl
      _ ≤ (H*H)*(100*xs.length) := Nat.mul_le_mul_left _ hsize
      _ = 100*(H*H*xs.length) := by ac_rfl
  have hgap : 3*(H*H*K) ≤ 10*(H*H*r) := by omega
  have hcanc : (H*H)*(3*K) ≤ (H*H)*(10*r) := by
    calc
      (H*H)*(3*K) = 3*(H*H*K) := by ac_rfl
      _ ≤ 10*(H*H*r) := hgap
      _ = (H*H)*(10*r) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left hcanc (Nat.mul_pos hH hH)

/-- Division-free normalized defect bound: for positive M this states
s*globalTriangle A M / M² ≥ 1/10 in rational units.
The cutoff can be floor(M/2); no divisibility assumption is required. -/
theorem actual_normalized_triangle_gap (A xs : List Nat) (q H N K M s : Nat)
    (hq : 0 < q) (hH : 0 < H)
    (hn : xs.Nodup) (hp : ∀ x ∈ xs, 0 < x)
    (hm : ∀ x ∈ xs, presentDifference A (q*x) = false)
    (hsize : 49*K ≤ 100*xs.length)
    (hscale : 49*(N*N) ≤ 100*(H*H*K))
    (hmoment : 1200*(q*q*q*squareSum xs) ≤ 103*(N*N))
    (hhalf : 2*H ≤ M) (hwidth : 2*M ≤ 3*(s*K)) :
    M*M ≤ 10*(s*globalTriangle A M) := by
  let r := (globalHoles (presentDifference A) H).length
  have hg : 3*K ≤ 10*r := actual_hole_gap A xs q H N K hq hH hn hp hm hsize hscale hmoment
  have hw : (M-H)*r ≤ globalTriangle A M := actual_triangle_weight A H M (by omega)
  have hhalf' : M ≤ 2*(M-H) := by omega
  have hwr : M*r ≤ 2*globalTriangle A M := by
    have hh := Nat.mul_le_mul_right r hhalf'
    rw [Nat.mul_assoc] at hh
    omega
  have h1 : 2*(M*M) ≤ 3*(s*K*M) := by
    calc
      2*(M*M) = (2*M)*M := by ac_rfl
      _ ≤ (3*(s*K))*M := Nat.mul_le_mul_right M hwidth
      _ = 3*(s*K*M) := by ac_rfl
  have h2 : 3*(s*K*M) ≤ 10*(s*(M*r)) := by
    calc
      3*(s*K*M) = (s*M)*(3*K) := by ac_rfl
      _ ≤ (s*M)*(10*r) := Nat.mul_le_mul_left _ hg
      _ = 10*(s*(M*r)) := by ac_rfl
  have h3 : s*(M*r) ≤ 2*(s*globalTriangle A M) := by
    calc
      s*(M*r) ≤ s*(2*globalTriangle A M) := Nat.mul_le_mul_left s hwr
      _ = 2*(s*globalTriangle A M) := by ac_rfl
  omega

#print axioms triangleWeight_filter
#print axioms globalHoles_cutoff
#print axioms actual_triangle_weight
#print axioms actual_hole_gap
#print axioms actual_normalized_triangle_gap
end SidonMoment
