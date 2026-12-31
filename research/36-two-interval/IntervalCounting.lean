import Lean

namespace Erdos36.IntervalCounting

/-- Integer points in a half-open interval of natural length. -/
def points (l : Int) (n : Nat) : List Int := (List.range n).map fun k : Nat => l + (k : Int)

/-- Direct enumeration of intersection points with [s,e). -/
def hits (l : Int) (n : Nat) (s e : Int) : Nat :=
  (points l n).countP fun v => decide (s ≤ v ∧ v < e)

def intersectionLength (l r s e : Int) : Int := max 0 (min r e - max l s)

theorem points_succ (l : Int) (n : Nat) :
    points l (n+1) = points l n ++ [l+(n:Int)] := by
  simp [points, List.range_succ]

theorem hits_succ (l : Int) (n : Nat) (s e : Int) :
    hits l (n+1) s e = hits l n s e + if s ≤ l+(n:Int) ∧ l+(n:Int) < e then 1 else 0 := by
  unfold hits
  rw [points_succ, List.countP_append]
  simp

/-- Exact count formula, including empty second intervals. -/
theorem hits_eq_intersectionLength (l : Int) (n : Nat) (s e : Int) :
    (hits l n s e : Int) = intersectionLength l (l+(n:Int)) s e := by
  induction n with
  | zero =>
      simp [hits, points, intersectionLength]
      omega
  | succ n ih =>
      rw [hits_succ]
      unfold intersectionLength at ih ⊢
      split <;> omega

theorem points_length (l : Int) (n : Nat) : (points l n).length = n := by
  simp [points]

theorem mem_points (l : Int) (n : Nat) (v : Int) :
    v ∈ points l n ↔ l ≤ v ∧ v < l+(n:Int) := by
  simp only [points, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨a, ha, h⟩
    omega
  · intro h
    refine ⟨(v-l).toNat, ?_, ?_⟩ <;> omega

theorem points_nodup (l : Int) (n : Nat) : (points l n).Nodup := by
  unfold points
  exact List.Pairwise.map (fun k : Nat => l + (k : Int))
    (fun a b hab => by omega) (List.nodup_range (n := n))

def inside (s e v : Int) : Bool := decide (s ≤ v ∧ v < e)

theorem countP_disjoint_or {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ v, ¬ (p v = true ∧ q v = true)) :
    L.countP (fun v => p v || q v) = L.countP p + L.countP q := by
  induction L with
  | nil => rfl
  | cons v L ih =>
      simp only [List.countP_cons, ih]
      have hv := h v
      cases hp : p v <;> cases hq : q v <;> simp_all <;> omega

theorem countP_three_intervals (L : List Int) (s1 e1 s2 e2 s3 e3 : Int)
    (h12 : e1 ≤ s2) (h13 : e1 ≤ s3) (h23 : e2 ≤ s3) :
    L.countP (fun v => inside s1 e1 v || (inside s2 e2 v || inside s3 e3 v)) =
      L.countP (inside s1 e1) + L.countP (inside s2 e2) + L.countP (inside s3 e3) := by
  have h1 : ∀ v, ¬ (inside s1 e1 v = true ∧
      (inside s2 e2 v || inside s3 e3 v) = true) := by
    intro v hv
    simp only [inside, Bool.or_eq_true, decide_eq_true_eq] at hv
    omega
  have h2 : ∀ v, ¬ (inside s2 e2 v = true ∧ inside s3 e3 v = true) := by
    intro v hv
    simp only [inside, decide_eq_true_eq] at hv
    omega
  rw [countP_disjoint_or L (inside s1 e1)
      (fun v => inside s2 e2 v || inside s3 e3 v) h1,
    countP_disjoint_or L (inside s2 e2) (inside s3 e3) h2]
  omega

#print axioms hits_eq_intersectionLength
#print axioms mem_points
#print axioms points_nodup
#print axioms countP_three_intervals

end Erdos36.IntervalCounting
