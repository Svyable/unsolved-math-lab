import WindowBand
import CenterSequence
import Budget

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Critical

/-- The finite critical-ratio lower bound, expressed as an actual duplicate-free
list of positive represented integers. The numeric square bound on q is decidable;
there is no distribution or density assumption. -/
theorem critical_density_finite (p T q : Nat) (hp : 1 < p)
    (ho : p % 2 = 1) (hT : 0 < T) (hq : 1 ≤ q)
    (hsq : columnCount p T + 1 ≤ q*q) :
    ∃ values : List Int,
      values.Nodup ∧
      (∀ n ∈ values, 0 < n ∧
        n ≤ (2*p*T*(columnCount p T+1) : Nat) ∧ ShortRepresentation p n) ∧
      T*columnCount p T ≤ 32*q*values.length := by
  classical
  obtain ⟨C, _, hgap, hactual, hbudget⟩ :=
    CenterSequence.actual_center_packing p T q hp ho hT hq
  let windowTime : Nat → Nat := fun c =>
    if h : ∃ t, T ≤ t ∧ t ≤ 2*T ∧ c = actualWindowSum p t
      then Classical.choose h else 0
  have htime : ∀ c ∈ C,
      T ≤ windowTime c ∧ windowTime c ≤ 2*T ∧
        c = actualWindowSum p (windowTime c) := by
    intro c hc
    have hex := hactual c hc
    dsimp only [windowTime]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  let v : Nat → List Int := fun c => criticalValues p (windowTime c) T q
  have hsepNat : 2*(4*p*T*q) < 12*p*T*q := by
    have hh := Budget.strict_band_separation (p*T) q
      (Nat.mul_pos (by omega) hT) (by omega)
    simpa only [Nat.mul_assoc] using hh
  have hsep : 2*((4*p*T*q : Nat) : Int) < ((12*p*T*q : Nat) : Int) := by
    omega
  have hprops : ∀ c ∈ C, ∀ n ∈ v c,
      0 < n ∧ n ≤ (2*p*T*(columnCount p T+1) : Nat) ∧
        ShortRepresentation p n ∧ Bands.InBand c (4*p*T*q : Nat) n := by
    intro c hc n hn
    have ht := htime c hc
    have hm := criticalValues_mem p (windowTime c) T q hp ho ht.2.1 n hn
    rw [← ht.2.2] at hm
    exact hm
  have hcounts : ∀ c ∈ C, 2^columnCount p T ≤ 2*(v c).length := by
    intro c hc
    have ht := htime c hc
    exact criticalValues_count p (windowTime c) T q hp ho hT ht.1 ht.2.1 hq hsq
  refine ⟨C.flatMap v, ?_, ?_, ?_⟩
  · apply Bands.flatMap_nodup C v (12*p*T*q) (4*p*T*q : Nat) hgap hsep
    · intro c hc n hn
      exact (hprops c hc n hn).2.2.2
    · intro c hc
      exact criticalValues_nodup p (windowTime c) T q ho
  · apply Bands.flatMap_preserves C v
    intro c hc n hn
    have hm := hprops c hc n hn
    exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
  · have hcount := Bands.flatMap_count C v (2^columnCount p T) hcounts
    apply Budget.final_budget (T*columnCount p T) (p*T) q
      C.length (2^columnCount p T) (C.flatMap v).length
    · simpa only [Nat.mul_assoc] using hbudget
    · exact columnCount_covers p T
    · exact hcount

#print axioms critical_density_finite

end Erdos845Critical
