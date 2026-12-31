module
public import Lean
@[expose] public section

namespace SidonDefectTransportIsolation

/-- Positive integer differences have a unique ordered realization. -/
def Sidon (S : Int → Prop) : Prop :=
  ∀ a b c d, S a → S b → S c → S d → a < b → c < d →
    b - a = d - c → a = c ∧ b = d

/-- Trichotomy for integers, proved from core tactics only
(`lt_trichotomy` lives in Mathlib, which this standalone file does
not import). -/
theorem int_trichotomy {a b : Int} : a < b ∨ a = b ∨ b < a := by
  by_cases h1 : a < b
  · exact Or.inl h1
  · by_cases h2 : a = b
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (by omega))

/-- Two distinct pairs of marks cannot share a sum: equal sums force
equal differences of the cross pairs, against Sidon uniqueness. This
is the engine of the left charging map in the isolation lemma. -/
theorem sum_unique {S : Int → Prop} (hS : Sidon S)
    {p q p' q' : Int} (hp : S p) (hq : S q) (hp' : S p') (hq' : S q')
    (hpq : p < q) (hp'q' : p' < q') (hsum : p + q = p' + q') :
    p = p' ∧ q = q' := by
  rcases int_trichotomy (a := p) (b := p') with h | h | h
  · have hqq' : q' < q := by omega
    have hdiff : p' - p = q - q' := by omega
    obtain ⟨e1, -⟩ := hS p p' q' q hp hp' hq' hq h hqq' hdiff
    omega
  · exact ⟨h, by omega⟩
  · have hqq' : q < q' := by omega
    have hdiff : p - p' = q' - q := by omega
    obtain ⟨e1, -⟩ := hS p' p q q' hp' hp hq hq' h hqq' hdiff
    omega

/-- Left charging map of the isolation lemma: two case-A quadruples
sharing their left pair (l, a) agree in b and r, hence in the class
d = b - a. The two outer pairs have the same sum b + r = b' + r' =
l + a + v, so `sum_unique` applies. (The orders a < b, a < b' are
kept for the quadruple shape; the sum argument does not need them.) -/
theorem left_charge_injective {S : Int → Prop} (hS : Sidon S)
    (v l a b r b' r' : Int)
    (hb : S b) (hr : S r) (hb' : S b') (hr' : S r')
    (_hab : a < b) (hbr : b < r) (_hab' : a < b') (hbr' : b' < r')
    (hs : (r - l) + (b - a) = v) (hs' : (r' - l) + (b' - a) = v) :
    b = b' ∧ r = r' := by
  have hsum : b + r = b' + r' := by omega
  exact sum_unique hS hb hr hb' hr' hbr hbr' hsum

/-- Right charging map of the isolation lemma: two case-A quadruples
sharing their right pair (a, r) agree in b and l, hence in the class
d = b - a. Here sums fail (b + y = x + w - v + 2d depends on d), so
the argument is by differences: two candidate classes give two
distinct pairs with the same difference d₂ - d₁. (The orders b < r,
b' < r are kept for the quadruple shape; the difference argument
does not need them.) -/
theorem right_charge_injective {S : Int → Prop} (hS : Sidon S)
    (v l a b r l' b' : Int)
    (hl : S l) (hb : S b) (hl' : S l') (hb' : S b')
    (hla : l < a) (hab : a < b) (_hbr : b < r)
    (_hla' : l' < a) (_hab' : a < b') (_hbr' : b' < r)
    (hs : (r - l) + (b - a) = v) (hs' : (r - l') + (b' - a) = v) :
    b = b' ∧ l = l' := by
  rcases int_trichotomy (a := b) (b := b') with h | h | h
  · have hll' : l < l' := by omega
    have hdiff : l' - l = b' - b := by omega
    obtain ⟨e1, -⟩ := hS l l' b b' hl hl' hb hb' hll' h hdiff
    omega
  · exact ⟨h, by omega⟩
  · have hll' : l' < l := by omega
    have hdiff : l - l' = b - b' := by omega
    obtain ⟨e1, -⟩ := hS l' l b' b hl' hl hb' hb hll' h hdiff
    omega

end SidonDefectTransportIsolation

#print axioms SidonDefectTransportIsolation.int_trichotomy
#print axioms SidonDefectTransportIsolation.sum_unique
#print axioms SidonDefectTransportIsolation.left_charge_injective
#print axioms SidonDefectTransportIsolation.right_charge_injective
