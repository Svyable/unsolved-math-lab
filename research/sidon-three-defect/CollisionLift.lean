import Lean
set_option warningAsError true
namespace SidonCollisionLift

def hole (r : Nat) : Nat := 1-r
def excess (r : Nat) : Nat := r-1

def mass (xs : List Nat) : Nat := xs.sum
def holes (xs : List Nat) : Nat := (xs.map hole).sum
def excesses (xs : List Nat) : Nat := (xs.map excess).sum

theorem balance (xs : List Nat) :
    mass xs + holes xs = xs.length + excesses xs := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    change (r + mass xs) + (hole r + holes xs) =
      (xs.length + 1) + (excess r + excesses xs)
    have hb : r + hole r = 1 + excess r := by unfold hole excess; omega
    omega

theorem excess_zero_iff (xs : List Nat) :
    excesses xs = 0 ↔ ∀ r ∈ xs, r ≤ 1 := by
  induction xs with
  | nil => simp [excesses]
  | cons r xs ih =>
    change excess r + excesses xs = 0 ↔ _
    constructor
    · intro h s hs
      rcases List.mem_cons.mp hs with he | ht
      · subst s
        have hz : excess r = 0 := by omega
        unfold excess at hz
        omega
      · exact (ih.mp (by omega)) s ht
    · intro h
      have hr := h r (by simp)
      have ht := ih.mpr (fun s hs => h s (List.mem_cons_of_mem _ hs))
      unfold excess
      omega

theorem holes_zero_iff (xs : List Nat) :
    holes xs = 0 ↔ ∀ r ∈ xs, 1 ≤ r := by
  induction xs with
  | nil => simp [holes]
  | cons r xs ih =>
    change hole r + holes xs = 0 ↔ _
    constructor
    · intro h s hs
      rcases List.mem_cons.mp hs with he | ht
      · subst s
        have hz : hole r = 0 := by omega
        unfold hole at hz
        omega
      · exact (ih.mp (by omega)) s ht
    · intro h
      have hr := h r (by simp)
      have ht := ih.mpr (fun s hs => h s (List.mem_cons_of_mem _ hs))
      unfold hole
      omega

theorem cap_iff_charges (xs : List Nat) :
    mass xs ≤ xs.length ↔ excesses xs ≤ holes xs := by
  have h := balance xs
  omega

theorem saturation_iff_charges (xs : List Nat) :
    mass xs = xs.length ↔ excesses xs = holes xs := by
  have h := balance xs
  omega

theorem sidon_saturation (xs : List Nat)
    (h : ∀ r ∈ xs, r ≤ 1) (full : mass xs = xs.length) :
    ∀ r ∈ xs, r = 1 := by
  have he := (excess_zero_iff xs).mpr h
  have hh := (saturation_iff_charges xs).mp full
  have hz : holes xs = 0 := by omega
  intro r hr
  have hr1 := (holes_zero_iff xs).mp hz r hr
  have hr2 := h r hr
  omega

def weightedMass : List (Nat × Nat) → Nat
  | [] => 0
  | (w,r)::xs => w*r + weightedMass xs

def weight : List (Nat × Nat) → Nat
  | [] => 0
  | (w,_)::xs => w + weight xs

def weightedHoles : List (Nat × Nat) → Nat
  | [] => 0
  | (w,r)::xs => w*hole r + weightedHoles xs

def weightedExcess : List (Nat × Nat) → Nat
  | [] => 0
  | (w,r)::xs => w*excess r + weightedExcess xs

theorem weighted_balance (xs : List (Nat × Nat)) :
    weightedMass xs + weightedHoles xs = weight xs + weightedExcess xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨w,r⟩
    have hb : r + hole r = 1 + excess r := by
      unfold hole excess
      omega
    have hm := congrArg (fun t : Nat => w*t) hb
    simp only [Nat.mul_add, Nat.mul_one] at hm
    simp only [weightedMass, weightedHoles, weightedExcess, weight]
    omega

theorem weighted_cap_iff (xs : List (Nat × Nat)) :
    weightedMass xs ≤ weight xs ↔ weightedExcess xs ≤ weightedHoles xs := by
  have h := weighted_balance xs
  omega

theorem weighted_zero_excess_iff (xs : List (Nat × Nat)) :
    weightedExcess xs = 0 ↔ ∀ p ∈ xs, 0 < p.1 → p.2 ≤ 1 := by
  induction xs with
  | nil => simp [weightedExcess]
  | cons p xs ih =>
    rcases p with ⟨w,r⟩
    change w*excess r + weightedExcess xs = 0 ↔ _
    constructor
    · intro h p hp hw
      rcases List.mem_cons.mp hp with he | ht
      · subst p
        have hz : w*excess r = 0 := by omega
        rcases Nat.mul_eq_zero.mp hz with h0 | h0
        · omega
        · unfold excess at h0
          omega
      · exact (ih.mp (by omega)) p ht hw
    · intro h
      have ht := ih.mpr (fun p hp hw => h p (List.mem_cons_of_mem _ hp) hw)
      by_cases hw : w = 0
      · simp [hw, ht]
      · have hr : r ≤ 1 := h (w,r) (by simp) (by omega)
        have hz : excess r = 0 := by unfold excess; omega
        simp [hz, ht]

theorem weighted_holes_lower (xs : List (Nat × Nat)) (m : Nat)
    (h : ∀ p ∈ xs, m ≤ p.1) :
    m * holes (xs.map Prod.snd) ≤ weightedHoles xs := by
  induction xs with
  | nil => simp [holes, weightedHoles]
  | cons p xs ih =>
    rcases p with ⟨w,r⟩
    have hw : m ≤ w := h (w,r) (by simp)
    have ht : ∀ p ∈ xs, m ≤ p.1 := by
      intro p hp
      exact h p (List.mem_cons_of_mem _ hp)
    have hi := ih ht
    have hm : m * hole r ≤ w * hole r :=
      Nat.mul_le_mul_right (hole r) hw
    change m * (hole r + holes (xs.map Prod.snd)) ≤
      w*hole r + weightedHoles xs
    rw [Nat.mul_add]
    exact Nat.add_le_add hm hi

theorem weighted_sidon_deficit (xs : List (Nat × Nat))
    (h : ∀ p ∈ xs, p.2 ≤ 1) :
    weightedMass xs + weightedHoles xs = weight xs := by
  have he := (weighted_zero_excess_iff xs).mpr (fun p hp _ => h p hp)
  have hb := weighted_balance xs
  omega

/-- Transfer a small weighted deficit plus independently bounded excess
to an actual hole bound. No Sidon hypothesis is silently imported. -/
theorem lifted_localization (xs : List (Nat × Nat)) (m D C : Nat)
    (h : ∀ p ∈ xs, m ≤ p.1)
    (hd : weight xs ≤ weightedMass xs + D)
    (hc : weightedExcess xs ≤ C) :
    m * holes (xs.map Prod.snd) ≤ D + C := by
  have hb := weighted_balance xs
  have hl := weighted_holes_lower xs m h
  omega

#print axioms balance
#print axioms excess_zero_iff
#print axioms holes_zero_iff
#print axioms cap_iff_charges
#print axioms saturation_iff_charges
#print axioms sidon_saturation
#print axioms weighted_balance
#print axioms weighted_cap_iff
#print axioms weighted_zero_excess_iff
#print axioms weighted_holes_lower
#print axioms weighted_sidon_deficit
#print axioms lifted_localization
end SidonCollisionLift
