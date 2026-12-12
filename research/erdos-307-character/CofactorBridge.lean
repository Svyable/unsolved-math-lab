import Lean

set_option warningAsError true
set_option autoImplicit false

namespace Erdos307.CofactorBridge

/-- Product, with no distinctness assumption. -/
def prod : List Nat → Nat
  | [] => 1
  | a :: xs => a * prod xs

/-- Reciprocal numerator, before dividing by the product. -/
def numer : List Nat → Nat
  | [] => 0
  | a :: xs => prod xs + a * numer xs

theorem prod_append (xs ys : List Nat) :
    prod (xs ++ ys) = prod xs * prod ys := by
  induction xs with
  | nil => simp [prod]
  | cons a xs ih => simp [prod, ih, Nat.mul_assoc]

theorem numer_append (xs ys : List Nat) :
    numer (xs ++ ys) = numer xs * prod ys + prod xs * numer ys := by
  induction xs with
  | nil => simp [numer, prod]
  | cons a xs ih =>
    simp [numer, prod, prod_append, ih, Nat.mul_add, Nat.add_mul,
      Nat.mul_assoc, Nat.add_assoc]

/-- Selecting one occurrence leaves its cofactor product. -/
theorem prod_insert (left right : List Nat) (p : Nat) :
    prod (left ++ p :: right) = p * prod (left ++ right) := by
  simp only [prod_append, prod]
  ac_rfl

/-- Split the numerator into the selected cofactor and multiples of p. -/
theorem numer_insert (left right : List Nat) (p : Nat) :
    numer (left ++ p :: right) =
      prod (left ++ right) + p * numer (left ++ right) := by
  simp only [numer_append, prod_append, numer, prod]
  simp only [Nat.mul_add]
  ac_rfl

/-- Slope two and defect four force the cofactor to be -4 modulo p.
The addition form remains meaningful even at p=0. -/
theorem cofactor_add_four_mod (left right : List Nat) (p : Nat)
    (h : numer (left ++ p :: right) + 4 = 2 * prod (left ++ p :: right)) :
    (prod (left ++ right) + 4) % p = 0 := by
  rw [numer_insert, prod_insert] at h
  have hm := congrArg (fun n : Nat => n % p) h
  simpa [Nat.add_mod, Nat.mul_mod] using hm

theorem cofactor_add_four_dvd (left right : List Nat) (p : Nat)
    (h : numer (left ++ p :: right) + 4 = 2 * prod (left ++ p :: right)) :
    p ∣ prod (left ++ right) + 4 := by
  exact Nat.dvd_of_mod_eq_zero (cofactor_add_four_mod left right p h)

/-- A subtraction-free modular argument gives the explicit cofactor residue. -/
theorem cofactor_mod (left right : List Nat) (p : Nat) (hp : 4 ≤ p)
    (h : numer (left ++ p :: right) + 4 = 2 * prod (left ++ p :: right)) :
    prod (left ++ right) % p = (p - 4) % p := by
  have hzero := cofactor_add_four_mod left right p h
  have hshift : prod (left ++ right) + p =
      prod (left ++ right) + 4 + (p - 4) := by omega
  calc
    prod (left ++ right) % p = (prod (left ++ right) + p) % p := by simp
    _ = (prod (left ++ right) + 4 + (p - 4)) % p := congrArg (fun n => n % p) hshift
    _ = ((prod (left ++ right) + 4) % p + (p - 4) % p) % p := Nat.add_mod _ _ _
    _ = (p - 4) % p := by rw [hzero]; simp

/-- Powering all factors commutes with their product. -/
theorem prod_map_pow (xs : List Nat) (e : Nat) :
    prod (xs.map (fun q => q ^ e)) = prod xs ^ e := by
  induction xs with
  | nil => simp [prod]
  | cons a xs ih => simp [prod, ih, Nat.mul_pow]

/-- A known cofactor residue transports to powered factors. -/
theorem cofactor_power_mod (xs : List Nat) (e p r : Nat)
    (h : prod xs % p = r) :
    prod (xs.map (fun q => q ^ e)) % p = r ^ e % p := by
  rw [prod_map_pow, Nat.pow_mod, h]

/-- The direct bridge to the finite modular-power character system.
Primality is not required: selected moduli merely satisfy p >= 4. -/
theorem cofactor_power_residue (left right : List Nat) (p e : Nat) (hp : 4 ≤ p)
    (h : numer (left ++ p :: right) + 4 = 2 * prod (left ++ p :: right)) :
    prod ((left ++ right).map (fun q => q ^ e)) % p = (p - 4) ^ e % p := by
  rw [prod_map_pow, Nat.pow_mod, cofactor_mod left right p hp h, ← Nat.pow_mod]

-- Controls include repeated factors, which the algebra deliberately permits.
example : prod [3, 3, 5] = 45 := by decide
example : numer [3, 3, 5] = 39 := by decide
example : numer [3, 5, 7] = prod [3, 7] + 5 * numer [3, 7] :=
  numer_insert [3] [7] 5

#print axioms prod_append
#print axioms numer_append
#print axioms prod_map_pow
#print axioms prod_insert
#print axioms numer_insert
#print axioms cofactor_add_four_mod
#print axioms cofactor_add_four_dvd
#print axioms cofactor_mod
#print axioms cofactor_power_mod
#print axioms cofactor_power_residue

end Erdos307.CofactorBridge
