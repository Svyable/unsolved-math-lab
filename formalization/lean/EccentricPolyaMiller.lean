namespace EccentricPolya.Miller

def q : Nat := 1000000

structure Edge where
  x : Nat
  y : Nat
  u : Nat
  v : Nat

def next (p m : Nat) (e : Edge) : Edge :=
  ⟨q*(m*e.x+p*e.v),q*(m*e.y+p*e.u),e.x,e.y⟩

def test (p m : Nat) (e : Edge) : Nat :=
  let a := m*e.x+2*p*e.v
  let b := m*e.y+2*p*e.u
  if e.y < e.x then (if b < a then 1 else if a < b then 2 else 0)
  else if e.x < e.y then (if b < a then 3 else if a < b then 4 else 0)
  else 0

def bonus (m t : Nat) (positive : Bool) : Nat :=
  (if decide (t ≤ 2) = positive then 0 else 2*m+1) + (if t = 2 ∨ t = 3 then 2 else 0)

def down (p : Nat) : Nat → Edge → Edge → Bool → Nat → Nat
  | 0, _, _, _, z => z
  | i+1, e, f, pos, z =>
    let t := test p (i+1) e
    if t = 0 ∨ t ≠ test p (i+1) f then 0
    else down p i (next p (i+1) e) (next p (i+1) f) (decide (t ≤ 2))
      (z + bonus (i+1) t pos)

def read (p M : Nat) : Nat :=
  if 0 < p ∧ 1 < M ∧ 4*p < q*M*M then
    down p (M-1) ⟨q*M,0,2,0⟩ ⟨2*q*M,0,2,0⟩ true 1
  else 0
end EccentricPolya.Miller
