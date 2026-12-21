/-
Copyright 2026 Svyable contributors.
Licensed under the Apache License, Version 2.0.
-/
import Lean

namespace TrisectionStabilization

def deficit (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => deficit g n + (g n + 2 - g (n + 1))

theorem telescope (g : Nat → Nat) (hstep : ∀ j, g (j + 1) ≤ g j + 2)
    (n : Nat) : g n + deficit g n = g 0 + 2 * n := by
  induction n with
  | zero => simp [deficit]
  | succ n ih =>
    have h := hstep n
    simp only [deficit]
    omega

/-- Conditional arithmetic reduction; no topological input is asserted here. -/
theorem stable_standard_defect (g : Nat → Nat) (hstep : ∀ j, g (j + 1) ≤ g j + 2)
    (k : Nat) (hstandard : g k = 2 * k) : deficit g k = g 0 := by
  have h := telescope g hstep k
  omega

theorem one_step_failure (g : Nat → Nat) (hstep : ∀ j, g (j + 1) ≤ g j + 2)
    (h0 : 0 < g 0) (k : Nat) (hstandard : g k = 2 * k) :
    ∃ j < k, g (j + 1) < g j + 2 := by
  have hd := stable_standard_defect g hstep k hstandard
  have step (n : Nat) (hn : 0 < deficit g n) :
      ∃ j < n, g (j + 1) < g j + 2 := by
    induction n with
    | zero => simp [deficit] at hn
    | succ n ih =>
      by_cases hh : 0 < deficit g n
      · obtain ⟨j, hj, hj'⟩ := ih hh
        exact ⟨j, by omega, hj'⟩
      · simp only [deficit] at hn
        exact ⟨n, by omega, by omega⟩
  exact step k (by omega)

end TrisectionStabilization

namespace WOW138

def vertices : List Nat := [0,1,2,3,4,5]
def edges : List (Nat × Nat) := [(0,4),(0,5),(1,4),(1,5),(2,4),(3,5)]
def adj (x y : Nat) : Bool := edges.contains (x,y) || edges.contains (y,x)

def sets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => let s := sets xs; s ++ s.map (x :: ·)

def independent : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => !(adj x y)) && independent xs

def squareAdj (x y : Nat) : Bool :=
  x != y && (adj x y || vertices.any (fun z => adj x z && adj z y))

def squareDegree (x : Nat) : Nat := (vertices.filter (squareAdj x)).length

def inducedPathsFrom : Nat → List Nat → List (List Nat)
  | 0, p => [p]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
      (x :: xs) :: (vertices.filter (fun y =>
        !(x :: xs).contains y && adj x y && xs.all (fun z => !(adj z y)))).flatMap
          (fun y => inducedPathsFrom k (y :: x :: xs))

def paths := vertices.flatMap (fun v => inducedPathsFrom 5 [v])

def longest := (paths.map List.length).foldl max 0

theorem max_independent_unique :
    ((sets vertices).filter (fun s => independent s && s.length ≥ 4)) = [[0,1,2,3]] := by decide

theorem square_degrees : vertices.map squareDegree = [5,5,3,3,4,4] := by decide

theorem original_distance_two :
    adj 0 1 = false ∧ adj 0 4 = true ∧ adj 4 1 = true := by decide

theorem path_five : longest = 5 := by decide

theorem fails_original_metric_bound : longest < (2 + 1) * 2 := by decide

end WOW138

#print axioms TrisectionStabilization.stable_standard_defect
#print axioms TrisectionStabilization.one_step_failure
#print axioms WOW138.max_independent_unique
#print axioms WOW138.square_degrees
#print axioms WOW138.path_five

namespace WOW138Robust

def verts : List Nat := List.range 18
def edges : List (Nat × Nat) :=
  (List.range 11).map (fun i => (i,i+1)) ++ [(0,12),(0,13),(11,14),(11,15),(11,16),(1,17)]

def adj (x y : Nat) : Bool := edges.contains (x,y) || edges.contains (y,x)
def adj2 (x y : Nat) : Bool := x != y && (adj x y || verts.any (fun z => adj x z && adj z y))

def ball (a : Nat → Nat → Bool) (v : Nat) : Nat → List Nat
  | 0 => [v]
  | n + 1 => let b := ball a v n; verts.filter (fun x => b.contains x || b.any (a x))

def d2 (x : Nat) : Nat := (verts.filter (adj2 x)).length

def explore : Nat → List Nat → List (List Nat)
  | 0, p => [p]
  | _ + 1, [] => []
  | k + 1, x :: xs =>
      (x :: xs) :: (verts.filter (fun y =>
        !(x :: xs).contains y && adj x y && xs.all (fun z => !(adj z y)))).flatMap
          (fun y => explore k (y :: x :: xs))

def longest := ((verts.flatMap (fun v => explore 17 [v])).map List.length).foldl max 0

-- Include/exclude recurrence for (maximum independent size, number of maximizers).
def best : Nat → List Nat → Nat × Nat
  | 0, _ => (0,1)
  | _ + 1, [] => (0,1)
  | k + 1, x :: xs =>
    let (off, co) := best k xs
    let (rest, ci) := best k (xs.filter (fun y => !(adj x y)))
    let on := rest + 1
    if on > off then (on, ci) else if on < off then (off, co) else (on, co + ci)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem exact_values :
    (verts.filter (fun v => d2 v = 6)) = [1,10] ∧ (verts.all (fun v => d2 v ≤ 6)) = true ∧
      (ball adj 1 8).contains 10 = false ∧ (ball adj 1 9).contains 10 = true ∧
      (ball adj2 1 4).contains 10 = false ∧ (ball adj2 1 5).contains 10 = true ∧
      best 18 verts = (11,1) ∧ longest = 14 := by decide

end WOW138Robust

#print axioms WOW138Robust.exact_values
