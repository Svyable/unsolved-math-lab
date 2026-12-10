module
public import Lean
@[expose] public section

namespace SidonDefectTransport

/-- Positive integer differences have a unique ordered realization. -/
def Sidon (S : Int → Prop) : Prop :=
  ∀ a b c d, S a → S b → S c → S d → a < b → c < d →
    b - a = d - c → a = c ∧ b = d

/-- Two lengths determine the same complementary class. -/
def SameClass (v d e : Int) : Prop := d = e ∨ d + e = v

/-- An inner pair and its wrapping companion force a distinct bulk class
when the inner pair stays at least h away from both outside marks. -/
theorem short_to_bulk (v l a b r h : Int)
    (hlab : l < a) (hab : a < b) (hbr : b < r)
    (hs : (r - l) + (b - a) = v)
    (hleft : h ≤ a - l) (hright : h ≤ r - b) :
    (b - l) + (r - a) = v ∧
    h ≤ b - l ∧ h ≤ r - a ∧ b - a < b - l ∧ b - a < r - a ∧ ¬ SameClass v (b - a) (b - l) := by
  unfold SameClass
  omega

/-- Among four distinct ordered marks with span less than v, exactly the
nested and crossing pairings can sum to v, and they do so together. -/
theorem pairing_classification (v l a b r : Int)
    (hab : a < b) (hspan : r - l < v) :
    ((r - l) + (b - a) = v ↔ (b - l) + (r - a) = v) ∧
    (a - l) + (r - b) ≠ v := by
  omega

/-- The ordered quadruple can be recovered from the macro class. Even
reversing the lengths inside the class cannot identify different quadruples. -/
theorem bulk_class_injective {S : Int → Prop} (hS : Sidon S)
    (v l a b r l' a' b' r' : Int)
    (hl : S l) (ha : S a) (hb : S b) (hr : S r)
    (hl' : S l') (ha' : S a') (hb' : S b') (hr' : S r')
    (hla : l < a) (hab : a < b) (hbr : b < r)
    (hla' : l' < a') (_hab' : a' < b') (_hbr' : b' < r')
    (hs : (r - l) + (b - a) = v)
    (hs' : (r' - l') + (b' - a') = v)
    (hc : SameClass v (b-l) (b'-l')) :
    l = l' ∧ a = a' ∧ b = b' ∧ r = r' := by
  rcases hc with h | h
  · obtain ⟨e₁,e₂⟩ := hS l b l' b' hl hb hl' hb' (by omega) (by omega) h
    have he : r-a = r'-a' := by omega
    obtain ⟨e₃,e₄⟩ := hS a r a' r' ha hr ha' hr' (by omega) (by omega) he
    exact ⟨e₁,e₃,e₂,e₄⟩
  · have he : b-l = r'-a' := by omega
    obtain ⟨e₁,e₂⟩ := hS l b a' r' hl hb ha' hr' (by omega) (by omega) he
    have he' : (r-a) = (b'-l') := by omega
    obtain ⟨e₃,e₄⟩ := hS a r l' b' ha hr hl' hb' (by omega) (by omega) he'
    omega

end SidonDefectTransport

#print axioms SidonDefectTransport.short_to_bulk
#print axioms SidonDefectTransport.pairing_classification
#print axioms SidonDefectTransport.bulk_class_injective
