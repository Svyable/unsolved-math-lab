import CharacterCertificate

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Erdos307.SupportParity

def signResidue (p : Nat) (b : Bool) : Nat := if b then p - 1 else 1

theorem signResidue_mul (p : Nat) (hp : 3 ≤ p) (b c : Bool) :
    (signResidue p b * signResidue p c) % p = signResidue p (b ^^ c) := by
  cases b <;> cases c
  · simp [signResidue, Nat.mod_eq_of_lt (by omega : 1 < p)]
  · simp [signResidue, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
  · simp [signResidue, Nat.mod_eq_of_lt (by omega : p - 1 < p)]
  · change ((p - 1) * (p - 1)) % p = 1
    have h1 : p - 1 = (p - 2) + 1 := by omega
    have h2 : p = (p - 2) + 2 := by omega
    have hsquare : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
      calc
        (p - 1) * (p - 1) = ((p - 2) + 1) * ((p - 2) + 1) := by rw [h1]
        _ = ((p - 2) + 2) * (p - 2) + 1 := by
          simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        _ = p * (p - 2) + 1 := by rw [← h2]
    rw [hsquare]
    simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt (by omega : 1 < p)]

theorem signResidue_injective (p : Nat) (hp : 3 ≤ p) :
    Function.Injective (signResidue p) := by
  intro b c h
  cases b <;> cases c <;> simp_all [signResidue] <;> omega

def selectedProduct : List Nat → (Nat → Nat) → (Nat → Bool) → Nat
  | [], _, _ => 1
  | i :: is, q, x => (if x i then q i else 1) * selectedProduct is q x

theorem selectedProduct_power (p e mask : Nat) (q : Nat → Nat) (x : Nat → Bool)
    (hTable : ∀ a b : Bool,
      (signResidue p a * signResidue p b) % p = signResidue p (a ^^ b)) :
    ∀ is : List Nat,
      (∀ i ∈ is, q i ^ e % p = signResidue p (mask.testBit i)) →
      selectedProduct is q x ^ e % p = signResidue p (dotOn is mask x) := by
  intro is
  induction is with
  | nil =>
    intro _
    have h1 : 1 % p = 1 := by simpa [signResidue] using hTable false false
    simpa [selectedProduct, dotOn, signResidue] using h1
  | cons i is ih =>
    intro h
    have hi : q i ^ e % p = signResidue p (mask.testBit i) := h i (by simp)
    have ht : selectedProduct is q x ^ e % p = signResidue p (dotOn is mask x) :=
      ih (fun j hj => h j (by simp [hj]))
    have h1 : 1 % p = 1 := by simpa [signResidue] using hTable false false
    rw [selectedProduct, Nat.mul_pow, Nat.mul_mod, ht]
    cases hx : x i with
    | false =>
      simpa [hx, dotOn, h1] using hTable false (dotOn is mask x)
    | true =>
      simpa [hx, dotOn, hi] using hTable (mask.testBit i) (dotOn is mask x)

private theorem xor_solve (a b c : Bool) (h : (a ^^ b) = c) :
    b = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem cofactor_implies_parity (p e mask fixed target : Nat)
    (is : List Nat) (q : Nat → Nat) (x : Nat → Bool) (beta gamma : Bool)
    (hTable : ∀ a b : Bool,
      (signResidue p a * signResidue p b) % p = signResidue p (a ^^ b))
    (hInjective : ∀ a b : Bool, signResidue p a = signResidue p b → a = b)
    (hfixed : fixed ^ e % p = signResidue p beta)
    (htarget : target ^ e % p = signResidue p gamma)
    (hcoeff : ∀ i ∈ is, q i ^ e % p = signResidue p (mask.testBit i))
    (hc : (fixed * selectedProduct is q x) % p = target % p) :
    dotOn is mask x = (beta ^^ gamma) := by
  have hp : (fixed * selectedProduct is q x) ^ e % p = target ^ e % p := by
    calc
      (fixed * selectedProduct is q x) ^ e % p =
          ((fixed * selectedProduct is q x) % p) ^ e % p :=
        Nat.pow_mod _ _ _
      _ = (target % p) ^ e % p := congrArg (fun n => n ^ e % p) hc
      _ = target ^ e % p := (Nat.pow_mod _ _ _).symm
  rw [Nat.mul_pow, Nat.mul_mod, hfixed,
    selectedProduct_power p e mask q x hTable is hcoeff, hTable, htarget] at hp
  exact xor_solve beta (dotOn is mask x) gamma (hInjective _ _ hp)

#print axioms selectedProduct_power
#print axioms cofactor_implies_parity

#print axioms signResidue_mul
#print axioms signResidue_injective
end Erdos307.SupportParity
