import Mathlib

namespace Erdos949Anchor

def band (r c x : ℝ) : Prop := c-r < x ∧ x < c+r

def S (r : ℝ) (x : ℝ) : Prop :=
  band r (-3) x ∨ band r (-2) x ∨ band r 2 x ∨ band r 3 x

def SumFree (s : ℝ → Prop) : Prop :=
  ∀ x y, s x → s y → ¬ s (x+y)

def Avoids (s a : ℝ → Prop) : Prop :=
  (∀ x, a x → ¬ s x) ∧ (∀ x y, a x → a y → ¬ s (x+y))

def Translate (s : ℝ → Prop) (a x : ℝ) : Prop := s (x+a)

theorem translate_disjoint {s : ℝ → Prop} (hf : SumFree s) {a : ℝ}
    (ha : s a) : ∀ x, Translate s a x → ¬ s x := by
  intro x hx hs
  exact hf x a hs ha hx

/-- The only remaining translation obligation is an exact four-variable
equation, including the diagonal. -/
theorem translate_criterion {s : ℝ → Prop} {a : ℝ}
    (hf : SumFree s) (ha : s a) :
    Avoids s (Translate s a) ↔
      ∀ u v z, s u → s v → s z → u+v ≠ z+2*a := by
  constructor
  · intro h u v z hu hv hz he
    have h1 : Translate s a (u-a) := by
      unfold Translate
      convert hu using 1 <;> ring
    have h2 : Translate s a (v-a) := by
      unfold Translate
      convert hv using 1 <;> ring
    have h3 : (u-a)+(v-a)=z := by linarith
    exact h.2 _ _ h1 h2 (h3.symm ▸ hz)
  · intro h
    refine ⟨translate_disjoint hf ha, ?_⟩
    intro x y hx hy hz
    exact h (x+a) (y+a) (x+y) hx hy hz (by ring)

/-- Every anchor has a unit neighbor, so one diagonal sum already fails.
This transport mechanism does not require sum-freeness. -/
theorem unit_neighbor_wall {s : ℝ → Prop}
    (hpos : s 2) (hneg : s (-2))
    (neighbor : ∀ a, s a → s (a+1) ∨ s (a-1)) :
    ∀ a, s a → ¬ Avoids s (Translate s a) := by
  intro a ha good
  rcases neighbor a ha with h | h
  · have hm : Translate s a 1 := by
      unfold Translate
      rwa [add_comm]
    exact good.2 1 1 hm hm (by norm_num; exact hpos)
  · have hm : Translate s a (-1) := by
      unfold Translate
      convert h using 1 <;> ring
    exact good.2 (-1) (-1) hm hm (by norm_num; exact hneg)

theorem sumFree_small {r : ℝ} (hr : r ≤ 1/3) : SumFree (S r) := by
  intro x y hx hy hz
  unfold S band at hx hy hz
  rcases hx with hx | hx | hx | hx <;>
    rcases hy with hy | hy | hy | hy <;>
    rcases hz with hz | hz | hz | hz <;> linarith [hx.1,hx.2,hy.1,hy.2,hz.1,hz.2]

theorem not_sumFree_large {r : ℝ} (hr : 1/3 < r) : ¬ SumFree (S r) := by
  intro hf
  have hx : S r (5/3) := by
    right; right; left
    unfold band
    constructor <;> linarith
  have hz : S r ((5/3)+(5/3)) := by
    right; right; right
    unfold band
    constructor <;> linarith
  exact hf _ _ hx hx hz

theorem sharp_radius (r : ℝ) : SumFree (S r) ↔ r ≤ 1/3 :=
  ⟨fun h => le_of_not_gt (fun hg => not_sumFree_large hg h), sumFree_small⟩

theorem all_anchors_fail {r : ℝ} (hr : 0 < r) :
    ∀ a, S r a → ¬ Avoids (S r) (Translate (S r) a) := by
  apply unit_neighbor_wall
  · right; right; left
    unfold band
    constructor <;> linarith
  · right; left
    unfold band
    constructor <;> linarith
  · intro a ha
    unfold S band at ha ⊢
    rcases ha with h | h | h | h
    · left; right; left
      constructor <;> linarith [h.1,h.2]
    · right; left
      constructor <;> linarith [h.1,h.2]
    · left; right; right; right
      constructor <;> linarith [h.1,h.2]
    · right; right; right; left
      constructor <;> linarith [h.1,h.2]

/-- Positive control: the original avoidance conclusion has an open interval
witness despite failure of every anchored translation. -/
theorem central_interval_works {r : ℝ} (hr : r ≤ 1/3) :
    Avoids (S r) (fun x => -1/2 < x ∧ x < 1/2) := by
  constructor
  · intro x hx hs
    unfold S band at hs
    rcases hs with h | h | h | h <;> linarith [hx.1,hx.2,h.1,h.2]
  · intro x y hx hy hs
    unfold S band at hs
    rcases hs with h | h | h | h <;> linarith [hx.1,hx.2,hy.1,hy.2,h.1,h.2]

theorem open_band_contained {r : ℝ} :
    ∀ x, 2-r < x → x < 2+r → S r x := by
  intro x hl hu
  exact Or.inr (Or.inr (Or.inl ⟨hl,hu⟩))

/-- Main free-variant falsifier, not the original conjecture. -/
theorem anchor_variant_false :
    ¬ (∀ s : ℝ → Prop, SumFree s → (∃ a, s a) →
        ∃ a, s a ∧ Avoids s (Translate s a)) := by
  intro h
  obtain ⟨a, ha, hg⟩ := h (S (1/3)) (sumFree_small le_rfl)
    ⟨2, open_band_contained 2 (by norm_num) (by norm_num)⟩
  exact all_anchors_fail (by norm_num) a ha hg

#print axioms translate_criterion
#print axioms unit_neighbor_wall
#print axioms sharp_radius
#print axioms all_anchors_fail
#print axioms central_interval_works
#print axioms open_band_contained
#print axioms anchor_variant_false

end Erdos949Anchor
