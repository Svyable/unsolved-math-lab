import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Prod

/-! # Finite counts behind the Sidon mean-spacing ledger -/

namespace SidonMeanSpacing.Counts

/-- When the marks are ordered, starting positions that contain both are an interval. -/
theorem mem_commonWindows {a b h c : ℤ} (hab : a ≤ b) :
    c ∈ Finset.Icc (b - h + 1) a ↔
      (a ∈ Finset.Icc c (c + h - 1) ∧ b ∈ Finset.Icc c (c + h - 1)) := by
  simp only [Finset.mem_Icc]
  omega

theorem card_commonWindows (a b h : ℤ) :
    ((Finset.Icc (b - h + 1) a).card : ℤ) = max 0 (h - (b - a)) := by
  rw [Int.card_Icc]
  omega

theorem card_phases_distinct_cells (q d : ℕ) :
    ((Finset.range q).filter (fun u => q ≤ u + d)).card = min d q := by
  have h : (Finset.range q).filter (fun u => q ≤ u + d) = Finset.Ico (q - d) q := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [h, Nat.card_Ico]
  omega

/-- Exact count using the grid cell indices themselves. -/
theorem card_distinct_grid_cells (q d : ℕ) (hq : 0 < q) :
    ((Finset.range q).filter (fun u => u / q ≠ (u + d) / q)).card = min d q := by
  have he :
      (Finset.range q).filter (fun u => u / q ≠ (u + d) / q) =
        (Finset.range q).filter (fun u => q ≤ u + d) := by
    apply Finset.filter_congr
    intro u hu
    have hu' := Finset.mem_range.mp hu
    rw [Nat.div_eq_of_lt hu', ne_comm, ne_eq, Nat.div_eq_zero_iff_lt hq]
    omega
  rw [he, card_phases_distinct_cells]

/-- Ordered positive-distance pairs before classifying the two marks. -/
def pairsAt (A : Finset ℤ) (d : ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun p => p.2 - p.1 = d)

def bulk (L R : Finset ℤ) (p : ℤ × ℤ) : Prop :=
  (p.1 ∉ L ∧ p.1 ∉ R) ∧ (p.2 ∉ L ∧ p.2 ∉ R)

def internal (E : Finset ℤ) (p : ℤ × ℤ) : Prop := p.1 ∈ E ∧ p.2 ∈ E

def cross (L R : Finset ℤ) (p : ℤ × ℤ) : Prop :=
  ¬ bulk L R p ∧ ¬ internal L p ∧ ¬ internal R p

instance (L R : Finset ℤ) : DecidablePred (bulk L R) :=
  fun _ => inferInstanceAs (Decidable ((_ ∉ L ∧ _ ∉ R) ∧ (_ ∉ L ∧ _ ∉ R)))

instance (E : Finset ℤ) : DecidablePred (internal E) :=
  fun _ => inferInstanceAs (Decidable (_ ∈ E ∧ _ ∈ E))

instance (L R : Finset ℤ) : DecidablePred (cross L R) :=
  fun _ => inferInstanceAs (Decidable (¬ bulk L R _ ∧ ¬ internal L _ ∧ ¬ internal R _))

theorem internal_not_bulk {L R : Finset ℤ} {p : ℤ × ℤ} (h : internal L p) :
    ¬ bulk L R p := fun hb => hb.1.1 h.1

theorem right_not_bulk {L R : Finset ℤ} {p : ℤ × ℤ} (h : internal R p) :
    ¬ bulk L R p := fun hb => hb.1.2 h.1

theorem right_not_left {L R : Finset ℤ} (hLR : Disjoint L R) {p : ℤ × ℤ}
    (h : internal R p) : ¬ internal L p :=
  fun hl => Finset.disjoint_left.mp hLR hl.1 h.1

/-- Opposite-end pairs are cross, not endpoint-internal. -/
theorem opposite_ends_cross {L R : Finset ℤ} (hLR : Disjoint L R) {p : ℤ × ℤ}
    (hl : p.1 ∈ L) (hr : p.2 ∈ R) : cross L R p :=
  ⟨fun h => h.1.1 hl,
   fun h => Finset.disjoint_left.mp hLR h.2 hr,
   fun h => Finset.disjoint_left.mp hLR hl h.1⟩

theorem ledger_split (A L R : Finset ℤ) (d : ℤ) (hLR : Disjoint L R) :
    ((pairsAt A d).filter (bulk L R)).card
      + ((pairsAt A d).filter (internal L)).card
      + ((pairsAt A d).filter (internal R)).card
      + ((pairsAt A d).filter (cross L R)).card = (pairsAt A d).card := by
  let s := pairsAt A d
  let t := s.filter (fun p => ¬ bulk L R p)
  let v := t.filter (fun p => ¬ internal L p)
  have h1 := Finset.card_filter_add_card_filter_not (s := s) (bulk L R)
  have h2 := Finset.card_filter_add_card_filter_not (s := t) (internal L)
  have h3 := Finset.card_filter_add_card_filter_not (s := v) (internal R)
  change (s.filter (bulk L R)).card + t.card = s.card at h1
  change (t.filter (internal L)).card + v.card = t.card at h2
  have hl : t.filter (internal L) = s.filter (internal L) := by
    change (s.filter (fun p => ¬ bulk L R p)).filter (internal L) = _
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro p _
    exact ⟨fun hp => hp.2, fun hp => ⟨internal_not_bulk hp, hp⟩⟩
  have hr : v.filter (internal R) = s.filter (internal R) := by
    dsimp only [v, t]
    rw [Finset.filter_filter, Finset.filter_filter]
    apply Finset.filter_congr
    intro p _
    exact ⟨fun hp => hp.2.2, fun hp => ⟨right_not_bulk hp, right_not_left hLR hp, hp⟩⟩
  have hc : v.filter (fun p => ¬ internal R p) = s.filter (cross L R) := by
    dsimp only [v, t]
    rw [Finset.filter_filter, Finset.filter_filter]
    rfl
  rw [hl] at h2
  rw [hr, hc] at h3
  change (s.filter (bulk L R)).card + (s.filter (internal L)).card +
    (s.filter (internal R)).card + (s.filter (cross L R)).card = s.card
  omega

theorem ledger_indicator (A L R : Finset ℤ) (d : ℤ) (hd : 0 < d)
    (hLR : Disjoint L R) (hSidon : ∀ d > 0, (pairsAt A d).card ≤ 1) :
    ((pairsAt A d).filter (bulk L R)).card
      + ((pairsAt A d).filter (internal L)).card
      + ((pairsAt A d).filter (internal R)).card
      + ((pairsAt A d).filter (cross L R)).card
      + (if (pairsAt A d).card = 0 then 1 else 0) = 1 := by
  rw [ledger_split A L R d hLR]
  have hc := hSidon d hd
  split <;> omega

#print axioms mem_commonWindows
#print axioms card_commonWindows
#print axioms card_phases_distinct_cells
#print axioms card_distinct_grid_cells
#print axioms opposite_ends_cross
#print axioms ledger_indicator
end SidonMeanSpacing.Counts
