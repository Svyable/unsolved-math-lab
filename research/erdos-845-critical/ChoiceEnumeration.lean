import Concentration
set_option autoImplicit false
set_option warningAsError true
namespace Erdos845Critical

/-- Sum the weights selected by a Boolean word. -/
def chooseSum : List Int → List Bool → Int
  | w :: ws, b :: bs => (if b then w else 0) + chooseSum ws bs
  | _, _ => 0

/-- Enumerate every Boolean word of the given length exactly once. -/
def allChoices : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (allChoices k).map (false :: ·) ++ (allChoices k).map (true :: ·)

theorem allChoices_length (k : Nat) : (allChoices k).length = 2^k := by
  induction k with
  | zero => simp [allChoices]
  | succ k ih =>
    simp only [allChoices, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem allChoices_member_length (k : Nat) :
    ∀ bs ∈ allChoices k, bs.length = k := by
  induction k with
  | zero => simp [allChoices]
  | succ k ih =>
    intro bs hbs
    simp only [allChoices, List.mem_append, List.mem_map] at hbs
    cases hbs with
    | inl hbs =>
      obtain ⟨xs, hxs, rfl⟩ := hbs
      simp only [List.length_cons, ih xs hxs]
    | inr hbs =>
      obtain ⟨xs, hxs, rfl⟩ := hbs
      simp only [List.length_cons, ih xs hxs]

/-- Injectivity is required only on the elements actually enumerated. -/
theorem nodup_map_on {α β : Type} (xs : List α) (f : α → β)
    (hnodup : xs.Nodup)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp [List.nodup_nil]
  | cons a xs ih =>
    have hparts := List.nodup_cons.mp hnodup
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro ha
      obtain ⟨b, hb, heq⟩ := List.mem_map.mp ha
      have hba := hinj b (by simp [hb]) a (by simp) heq
      exact hparts.1 (hba ▸ hb)
    · apply ih hparts.2
      intro b hb c hc heq
      exact hinj b (by simp [hb]) c (by simp [hc]) heq

theorem allChoices_nodup (k : Nat) : (allChoices k).Nodup := by
  induction k with
  | zero => simp [allChoices, List.nodup_cons, List.nodup_nil]
  | succ k ih =>
    rw [allChoices, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · apply nodup_map_on _ _ ih
      intro a _ b _ heq
      exact (List.cons.inj heq).2
    · apply nodup_map_on _ _ ih
      intro a _ b _ heq
      exact (List.cons.inj heq).2
    · intro a ha b hb heq
      obtain ⟨xs, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨ys, _, rfl⟩ := List.mem_map.mp hb
      simp at heq

theorem subsetSums_eq_map_chooseSum (ws : List Int) :
    subsetSums ws = (allChoices ws.length).map (chooseSum ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hfalse : (chooseSum (w :: ws) ∘ (fun x : List Bool => false :: x)) =
        chooseSum ws := by
      funext x
      change chooseSum (w :: ws) (false :: x) = chooseSum ws x
      simp [chooseSum]
    have htrue : (chooseSum (w :: ws) ∘ (fun x : List Bool => true :: x)) =
        ((fun x : Int => w + x) ∘ chooseSum ws) := by
      funext x
      change chooseSum (w :: ws) (true :: x) = w + chooseSum ws x
      simp [chooseSum]
    simp only [subsetSums, List.length_cons, allChoices, ih, List.map_append, List.map_map]
    rw [hfalse, htrue]

theorem subsetSums_nodup_of_choice_injective (ws : List Int)
    (hinj : ∀ xs ys : List Bool, xs.length = ws.length → ys.length = ws.length →
      chooseSum ws xs = chooseSum ws ys → xs = ys) :
    (subsetSums ws).Nodup := by
  rw [subsetSums_eq_map_chooseSum]
  apply nodup_map_on _ _ (allChoices_nodup ws.length)
  intro xs hxs ys hys heq
  exact hinj xs ys (allChoices_member_length ws.length xs hxs)
    (allChoices_member_length ws.length ys hys) heq

/-- Every enumerated sum has an actual list of selected terms, in the original order. -/
theorem mem_subsetSums {ws : List Int} {s : Int} (hs : s ∈ subsetSums ws) :
    ∃ terms : List Int, terms.Sublist ws ∧ total terms = s := by
  induction ws generalizing s with
  | nil =>
    have hz : s = 0 := by simpa [subsetSums] using hs
    subst s
    exact ⟨[], List.Sublist.refl [], rfl⟩
  | cons w ws ih =>
    simp only [subsetSums, List.mem_append, List.mem_map] at hs
    cases hs with
    | inl hs =>
      obtain ⟨terms, ht, hsum⟩ := ih hs
      exact ⟨terms, List.Sublist.cons w ht, hsum⟩
    | inr hs =>
      obtain ⟨x, hx, rfl⟩ := hs
      obtain ⟨terms, ht, hsum⟩ := ih hx
      exact ⟨w::terms, List.Sublist.cons_cons w ht, by simpa using congrArg (w + ·) hsum⟩

#print axioms allChoices_length
#print axioms allChoices_member_length
#print axioms allChoices_nodup
#print axioms subsetSums_eq_map_chooseSum
#print axioms subsetSums_nodup_of_choice_injective
#print axioms mem_subsetSums
end Erdos845Critical
