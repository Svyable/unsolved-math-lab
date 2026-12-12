import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Prod
import RoleCut

namespace SidonRoleCut

/-- Charge an originally used one-sided lag to a deletion and one of four roles. -/
def LagSlot (A : Int → Prop) (x a b : Int) (j : Fin 4) : Prop :=
  match j.val with
  | 0 => a = b
  | 1 => ∃ d, A d ∧ a ≤ d ∧ a+d=x+b
  | 2 => ∃ d, A d ∧ d < a ∧ a+d=x+b
  | _ => ∃ c, A c ∧ a-c=x-b

theorem lagSlot_unique {A : Int → Prop} {x a a' b : Int} {j : Fin 4}
    (hs : Sidon A) (hx : ¬ A x) (ha : A a) (ha' : A a') (hb : A b)
    (h : LagSlot A x a b j) (h' : LagSlot A x a' b j) : a = a' := by
  fin_cases j
  · change a=b at h
    change a'=b at h'
    omega
  · change ∃ d, A d ∧ a ≤ d ∧ a+d=x+b at h
    change ∃ d, A d ∧ a' ≤ d ∧ a'+d=x+b at h'
    obtain ⟨d,hd,had,hEq⟩ := h
    obtain ⟨d',hd',had',hEq'⟩ := h'
    rcases hs a d a' d' ha hd ha' hd' (by omega) with k | k <;> omega
  · change ∃ d, A d ∧ d < a ∧ a+d=x+b at h
    change ∃ d, A d ∧ d < a' ∧ a'+d=x+b at h'
    obtain ⟨d,hd,had,hEq⟩ := h
    obtain ⟨d',hd',had',hEq'⟩ := h'
    rcases hs a d a' d' ha hd ha' hd' (by omega) with k | k <;> omega
  · change ∃ c, A c ∧ a-c=x-b at h
    change ∃ c, A c ∧ a'-c=x-b at h'
    obtain ⟨c,hc,hEq⟩ := h
    obtain ⟨c',hc',hEq'⟩ := h'
    have hxb : x ≠ b := fun e => hx (e.symm ▸ hb)
    rcases hs a c' a' c ha hc' ha' hc (by omega) with k | k <;> omega

theorem lagSlot_exists {A : Int → Prop} {x a c d : Int} {D : Finset Int}
    (hx : ¬ A x) (hR : Repair A x D.toList)
    (ha : A a) (hc : A c) (hd : A d) (he : d-c=x-a) :
    ∃ b ∈ D, A b ∧ ∃ j : Fin 4, LagSlot A x a b j := by
  by_cases hA : a ∈ D
  · exact ⟨a,hA,ha,0,rfl⟩
  by_cases hC : c ∈ D
  · by_cases hAD : a ≤ d
    · exact ⟨c,hC,hc,1,d,hd,hAD,by omega⟩
    · exact ⟨c,hC,hc,2,d,hd,by omega,by omega⟩
  by_cases hD : d ∈ D
  · exact ⟨d,hD,hd,3,c,hc,by omega⟩
  have h := hR x c a d (Or.inl rfl) (Or.inr ⟨hc,by simpa using hC⟩)
    (Or.inr ⟨ha,by simpa using hA⟩) (Or.inr ⟨hd,by simpa using hD⟩) (by omega)
  rcases h with k | k
  · exact False.elim (hx (k.1.symm ▸ ha))
  · exact False.elim (hx (k.1.symm ▸ hd))

/-- Any distinct subset of previously used lags consumes at most four slots per deletion. -/
theorem repair_lag_capacity {A : Int → Prop} {x : Int} (K D : Finset Int)
    (hs : Sidon A) (hx : ¬ A x) (hR : Repair A x D.toList)
    (hK : ∀ a ∈ K, A a ∧ ∃ c d, A c ∧ A d ∧ c < d ∧ d-c=x-a) :
    K.card ≤ 4 * D.card := by
  classical
  have he : ∀ a ∈ K, ∃ y : Int × Fin 4, y.1 ∈ D ∧ A y.1 ∧ LagSlot A x a y.1 y.2 := by
    intro a ha
    obtain ⟨hA,c,d,hc,hd,_,hEq⟩ := hK a ha
    obtain ⟨b,hb,hbA,j,hSlot⟩ := lagSlot_exists hx hR hA hc hd hEq
    exact ⟨(b,j),hb,hbA,hSlot⟩
  let f : Int → Int × Fin 4 := fun a =>
    if ha : a ∈ K then Classical.choose (he a ha) else (0,0)
  have hF : ∀ a ∈ K, (f a).1 ∈ D ∧ A (f a).1 ∧ LagSlot A x a (f a).1 (f a).2 := by
    intro a ha
    simpa only [f, dif_pos ha] using Classical.choose_spec (he a ha)
  have h := Finset.card_le_card_of_injOn f (s := K) (t := D ×ˢ (Finset.univ : Finset (Fin 4)))
    (fun a ha => Finset.mem_product.mpr ⟨(hF a ha).1,Finset.mem_univ _⟩)
    (by
      intro a ha a' ha' e
      have h1 := hF a ha
      have h2 := hF a' ha'
      rw [← e] at h2
      exact lagSlot_unique hs hx (hK a ha).1 (hK a' ha').1 h1.2.1 h1.2.2 h2.2.2)
  have h4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
  simpa [h4, Nat.mul_comm] using h

private theorem sidon_list {L : List Int}
    (H : ∀ i j k l : Fin L.length,
      L.get i + L.get j = L.get k + L.get l →
      (L.get i = L.get k ∧ L.get j = L.get l) ∨
      (L.get i = L.get l ∧ L.get j = L.get k)) : Sidon (fun z => z ∈ L) := by
  intro a b c d ha hb hc hd he
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hb
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp hc
  obtain ⟨l,hl⟩ := List.mem_iff_get.mp hd
  rw [← hi,← hj,← hk,← hl] at he ⊢
  exact H i j k l he

def sharpA : List Int := [0,2,7,8,11]
def sharpB : List Int := [0,7,8,11,13]
def sharpK : Finset Int := {2,7,8,11}

/-- Four actual used lags and one actual deletion; the factor four is sharp. -/
theorem lag_capacity_sharp :
    Sidon (fun z => z ∈ sharpA) ∧
    13 ∉ sharpA ∧ Repair (fun z => z ∈ sharpA) 13 [2] ∧
    sharpK.card = 4 ∧
    (∀ a ∈ sharpK, a ∈ sharpA ∧
      ∃ c d, c ∈ sharpA ∧ d ∈ sharpA ∧ c < d ∧ d-c=13-a) := by
  refine ⟨sidon_list (L := sharpA) (by decide), by decide, ?_, by decide, ?_⟩
  · have H := sidon_list (L := sharpB) (by decide)
    have e : (fun z : Int => z=13 ∨ (z ∈ sharpA ∧ z ∉ [2])) = (fun z => z ∈ sharpB) := by
      funext z
      apply propext
      simp [sharpA,sharpB]
      omega
    unfold Repair
    rw [e]
    exact H
  · intro a ha
    simp only [sharpK,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨by decide,0,11,by decide,by decide,by decide,by decide⟩
    · exact ⟨by decide,2,8,by decide,by decide,by decide,by decide⟩
    · exact ⟨by decide,2,7,by decide,by decide,by decide,by decide⟩
    · exact ⟨by decide,0,2,by decide,by decide,by decide,by decide⟩

#print axioms lag_capacity_sharp

#print axioms lagSlot_unique
#print axioms lagSlot_exists
#print axioms repair_lag_capacity

end SidonRoleCut
