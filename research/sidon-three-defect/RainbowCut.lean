import Lean

namespace SidonRainbowCut

/-- The destination classes of edges crossing a partition of the gap labels. -/
def arrivals (cls : Nat → Nat) (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: bs =>
    if cls a = cls b then arrivals cls b bs
    else cls b :: arrivals cls b bs

/-- Colors of the crossing edges: actual sums of adjacent gaps. -/
def crossing (cls : Nat → Nat) (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: bs =>
    if cls a = cls b then crossing cls b bs
    else (a+b) :: crossing cls b bs

def steps (a : Nat) : List Nat → List Nat
  | [] => []
  | b :: bs => (a+b) :: steps b bs

theorem arrivals_length (cls : Nat → Nat) (a : Nat) (bs : List Nat) :
    (arrivals cls a bs).length = (crossing cls a bs).length := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : cls a = cls b <;> simp [arrivals, crossing, h, ih]

/-- All occupied classes occur either at the start or at a crossing arrival. -/
theorem cover_classes (cls : Nat → Nat) (a : Nat) (bs : List Nat) :
    (a :: bs).map cls ⊆ cls a :: arrivals cls a bs := by
  induction bs generalizing a with
  | nil => simp
  | cons b bs ih =>
    intro x hx
    simp only [List.map_cons, List.mem_cons] at hx
    rcases hx with hx | hx | hx
    · exact List.mem_cons.mpr (Or.inl hx)
    · by_cases h : cls a = cls b
      · simp [arrivals, h, hx]
      · simp [arrivals, h, hx]
    · have hm : x ∈ (b :: bs).map cls := by
        simp only [List.map_cons, List.mem_cons]
        exact Or.inr hx
      have hh := ih b hm
      by_cases h : cls a = cls b
      · simpa [arrivals, h] using hh
      · exact List.mem_cons_of_mem _ (by simpa [arrivals, h] using hh)

theorem crossing_sublist (cls : Nat → Nat) (a : Nat) (bs : List Nat) :
    crossing cls a bs <+ steps a bs := by
  induction bs generalizing a with
  | nil => exact List.Sublist.slnil
  | cons b bs ih =>
    by_cases h : cls a = cls b
    · simpa [crossing, steps, h] using (ih b).cons (a+b)
    · simpa [crossing, steps, h] using (ih b).cons₂ (a+b)

/-- A rainbow path through q occupied classes needs q-1 different
crossing colors. Each color belongs either to the available palette or
to an exceptional palette. The pair-sum uniqueness premise is explicit. -/
theorem partition_budget (cls : Nat → Nat) (a : Nat)
    (bs reps allowed exceptional : List Nat)
    (hr : reps.Nodup) (hcover : reps ⊆ (a :: bs).map cls)
    (hs : (steps a bs).Nodup)
    (hp : crossing cls a bs ⊆ allowed ++ exceptional) :
    reps.length ≤ allowed.length + exceptional.length + 1 := by
  have h₁ := hr.length_le_of_subset (fun _ hx => cover_classes cls a bs (hcover hx))
  have h₂ := ((crossing_sublist cls a bs).nodup hs).length_le_of_subset hp
  have he := arrivals_length cls a bs
  simp only [List.length_cons] at h₁
  simp only [List.length_append] at h₂
  omega

/-- The exact number of crossing labels outside the permitted palette
is a lower bound on the required exceptional rank-two allocations. -/
theorem exception_budget (cls : Nat → Nat) (a : Nat)
    (bs reps allowed : List Nat)
    (hr : reps.Nodup) (hcover : reps ⊆ (a :: bs).map cls)
    (hs : (steps a bs).Nodup) :
    reps.length ≤ allowed.length +
      ((crossing cls a bs).filter (fun d => decide (d ∉ allowed))).length + 1 := by
  apply partition_budget cls a bs reps allowed _ hr hcover hs
  intro d hd
  apply List.mem_append.mpr
  by_cases h : d ∈ allowed
  · exact Or.inl h
  · exact Or.inr (by simp [List.mem_filter, hd, h])

end SidonRainbowCut

#print axioms SidonRainbowCut.arrivals_length
#print axioms SidonRainbowCut.cover_classes
#print axioms SidonRainbowCut.crossing_sublist
#print axioms SidonRainbowCut.partition_budget
#print axioms SidonRainbowCut.exception_budget
