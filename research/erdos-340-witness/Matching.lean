import Std

set_option autoImplicit false

namespace Sidon340.FiniteCover

universe u v

/-- A matching partition: pair blocks are edges and singleton blocks are
unmatched vertices. On a duplicate-free list no vertex can be reused. -/
inductive Matching {α : Type u} (R : α → α → Prop) : List α → Nat → Prop where
  | nil : Matching R [] 0
  | single {W : List α} {k : Nat} (a : α) :
      Matching R W k → Matching R (a :: W) k
  | pair {W : List α} {k : Nat} (a b : α) :
      R a b → Matching R W k → Matching R (a :: b :: W) (k + 1)
  | perm {W V : List α} {k : Nat} :
      W.Perm V → Matching R W k → Matching R V k

def Overlap {α : Type u} {δ : Type v} (hit : δ → α → Bool) (a b : α) : Prop :=
  ∃ d, hit d a = true ∧ hit d b = true

def Covers {α : Type u} {δ : Type v} (hit : δ → α → Bool)
    (D : List δ) (W : List α) : Prop :=
  ∀ a, a ∈ W → ∃ d, d ∈ D ∧ hit d a = true

theorem length_le_two_of_no_three {α : Type u} (W : List α) (hn : W.Nodup)
    (h : ∀ a, a ∈ W → ∀ b, b ∈ W → ∀ c, c ∈ W →
      a = b ∨ a = c ∨ b = c) : W.length ≤ 2 := by
  cases W with
  | nil => simp
  | cons a W =>
      cases W with
      | nil => simp
      | cons b W =>
          cases W with
          | nil => simp
          | cons c W =>
              have hna := (List.nodup_cons.mp hn).1
              have hnb := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
              rcases h a (by simp) b (by simp) c (by simp) with hab | hac | hbc
              · exact False.elim (hna (by simp [hab]))
              · exact False.elim (hna (by simp [hac]))
              · exact False.elim (hnb (by simp [hbc]))

theorem degree_two_of_no_three {α : Type u} {δ : Type v}
    (hit : δ → α → Bool) (W : List α) (hn : W.Nodup)
    (h : ∀ d a, a ∈ W → hit d a = true →
      ∀ b, b ∈ W → hit d b = true → ∀ c, c ∈ W → hit d c = true →
      a = b ∨ a = c ∨ b = c) :
    ∀ d, (W.filter (hit d)).length ≤ 2 := by
  intro d
  apply length_le_two_of_no_three _ (List.Nodup.sublist List.filter_sublist hn)
  intro a ha b hb c hc
  have ha' := List.mem_filter.mp ha
  have hb' := List.mem_filter.mp hb
  have hc' := List.mem_filter.mp hc
  exact h d a ha'.1 ha'.2 b hb'.1 hb'.2 c hc'.1 hc'.2

theorem matching_bound {α : Type u} {R : α → α → Prop} {W : List α} {k : Nat}
    (hm : Matching R W k) : 2 * k ≤ W.length := by
  induction hm with
  | nil => simp
  | single a _ ih => simp only [List.length_cons]; omega
  | pair a b _ _ ih => simp only [List.length_cons]; omega
  | perm hp _ ih => rw [← hp.length_eq]; exact ih

theorem empty_matching {α : Type u} (R : α → α → Prop) (W : List α) :
    Matching R W 0 := by
  induction W with
  | nil => exact .nil
  | cons a W ih => exact .single a ih

/-- Every cover in an incidence system of degree two yields a matching. -/
theorem matching_of_cover {α : Type u} {δ : Type v} (hit : δ → α → Bool)
    (D : List δ) (W : List α) (hc : Covers hit D W)
    (hdeg : ∀ d, d ∈ D → (W.filter (hit d)).length ≤ 2) :
    ∃ k, Matching (Overlap hit) W k ∧ W.length ≤ D.length + k := by
  induction D generalizing W with
  | nil =>
      have hw : W = [] := by
        cases W with
        | nil => rfl
        | cons a W =>
          obtain ⟨d, hd, _⟩ := hc a (by simp)
          simp at hd
      subst W
      exact ⟨0, .nil, by simp⟩
  | cons d D ih =>
      let V := W.filter (fun a => !(hit d a))
      have hcV : Covers hit D V := by
        intro a ha
        have ha' := List.mem_filter.mp ha
        obtain ⟨e, he, hea⟩ := hc a ha'.1
        rcases List.mem_cons.mp he with he | he
        · subst e
          simp [hea] at ha'
        · exact ⟨e, he, hea⟩
      have hdV : ∀ e, e ∈ D → (V.filter (hit e)).length ≤ 2 := by
        intro e he
        have hs : V.Sublist W := List.filter_sublist
        exact Nat.le_trans ((hs.filter (hit e)).length_le) (hdeg e (by simp [he]))
      obtain ⟨k, hmk, hk⟩ := ih V hcV hdV
      have hp := List.filter_append_perm (hit d) W
      have hlen : (W.filter (hit d)).length + V.length = W.length := by
        simpa only [List.length_append] using hp.length_eq
      have hd := hdeg d (by simp)
      have hmemb : ∀ a, a ∈ W.filter (hit d) → hit d a = true := by
        intro a ha
        exact (List.mem_filter.mp ha).2
      cases hf : W.filter (hit d) with
      | nil =>
          have hperm : V.Perm W := by simpa [hf, V] using hp
          exact ⟨k, .perm hperm hmk, by simp only [hf, List.length_nil] at hlen; simp only [List.length_cons]; omega⟩
      | cons a as =>
          cases as with
          | nil =>
              have hperm : (a :: V).Perm W := by simpa [hf, V] using hp
              exact ⟨k, .perm hperm (.single a hmk), by simp only [hf, List.length_nil, List.length_cons] at hlen; simp only [List.length_cons]; omega⟩
          | cons b bs =>
              have hbs : bs = [] := by
                simp only [hf, List.length_cons] at hd
                apply List.length_eq_zero_iff.mp
                omega
              subst bs
              have ha : hit d a = true := hmemb a (by simp [hf])
              have hb : hit d b = true := hmemb b (by simp [hf])
              have hperm : (a :: b :: V).Perm W := by simpa [hf, V] using hp
              refine ⟨k + 1, .perm hperm (.pair a b ⟨d, ha, hb⟩ hmk), ?_⟩
              simp only [hf, List.length_nil, List.length_cons] at hlen
              simp only [List.length_cons]
              omega

/-- A matching constructs a cover with one deletion per pair or singleton. -/
theorem cover_of_matching {α : Type u} {δ : Type v} (hit : δ → α → Bool)
    {W : List α} {k : Nat} (hm : Matching (Overlap hit) W k)
    (hne : ∀ a, a ∈ W → ∃ d, hit d a = true) :
    ∃ D, Covers hit D W ∧ D.length + k = W.length := by
  induction hm with
  | nil => exact ⟨[], by simp [Covers], by simp⟩
  | @single W k a hm ih =>
      obtain ⟨d, hd⟩ := hne a (by simp)
      obtain ⟨D, hc, he⟩ := ih (fun a ha => hne a (by simp [ha]))
      refine ⟨d :: D, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with hb | hb
        · subst b
          exact ⟨d, by simp, hd⟩
        · obtain ⟨e, heD, heb⟩ := hc b hb
          exact ⟨e, by simp [heD], heb⟩
      · simp only [List.length_cons]
        omega
  | @pair W k a b hab hm ih =>
      obtain ⟨d, hda, hdb⟩ := hab
      obtain ⟨D, hc, he⟩ := ih (fun a ha => hne a (by simp [ha]))
      refine ⟨d :: D, ?_, ?_⟩
      · intro c hcW
        rcases List.mem_cons.mp hcW with hcW | hcW
        · subst c
          exact ⟨d, by simp, hda⟩
        · rcases List.mem_cons.mp hcW with hcW | hcW
          · subst c
            exact ⟨d, by simp, hdb⟩
          · obtain ⟨e, heD, hec⟩ := hc c hcW
            exact ⟨e, by simp [heD], hec⟩
      · simp only [List.length_cons]
        omega
  | @perm W V k hp hm ih =>
      obtain ⟨D, hc, he⟩ := ih (fun a ha => hne a (hp.mem_iff.mp ha))
      exact ⟨D, (fun a ha => hc a (hp.mem_iff.mpr ha)), he.trans hp.length_eq⟩

private theorem exists_largest (P : Nat → Prop) (n : Nat) (h0 : P 0)
    (hb : ∀ k, P k → k ≤ n) : ∃ k, P k ∧ ∀ j, P j → j ≤ k := by
  induction n with
  | zero => exact ⟨0, h0, hb⟩
  | succ n ih =>
      classical
      by_cases hn : P (n + 1)
      · exact ⟨n + 1, hn, hb⟩
      · apply ih
        intro k hk
        have := hb k hk
        have : k ≠ n + 1 := by intro he; subst k; exact hn hk
        omega

/-- The finite minimum cover and maximum matching are attained, including at
the empty vertex list. The forest property is not a premise. -/
theorem minimum_cover_eq_vertices_sub_maximum_matching
    {α : Type u} {δ : Type v} (hit : δ → α → Bool) (W : List α)
    (hne : ∀ a, a ∈ W → ∃ d, hit d a = true)
    (hdeg : ∀ d, (W.filter (hit d)).length ≤ 2) :
    ∃ k D,
      Matching (Overlap hit) W k ∧
      (∀ j, Matching (Overlap hit) W j → j ≤ k) ∧
      Covers hit D W ∧
      D.length = W.length - k ∧
      (∀ E, Covers hit E W → D.length ≤ E.length) := by
  obtain ⟨k, hm, hmax⟩ := exists_largest (Matching (Overlap hit) W) W.length
    (empty_matching (Overlap hit) W)
    (fun j hj => by have := matching_bound hj; omega)
  obtain ⟨D, hc, he⟩ := cover_of_matching hit hm hne
  refine ⟨k, D, hm, hmax, hc, by omega, ?_⟩
  intro E hE
  obtain ⟨j, hj, hlen⟩ := matching_of_cover hit E W hE (fun d _ => hdeg d)
  have := hmax j hj
  omega

end Sidon340.FiniteCover
