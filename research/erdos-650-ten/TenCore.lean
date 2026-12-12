import Lean
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace Erdos650Ten

/-- Refined two-cut counts, with at most one lost right pair. -/
theorem unique_deficiency (s m l r : Nat)
    (hs : s ≤ 10) (hd : m+l+r < s)
    (hl : s ≤ m*l) (hr : s ≤ m*r+1) :
    s=10 ∧ m=5 ∧ l=2 ∧ r=2 := by
  have hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨
      m=6 ∨ m=7 ∨ m=8 ∨ m=9 := by omega
  rcases hm with h|h|h|h|h|h|h|h|h|h <;> subst m <;> omega

/-- Sorted nine-point neighborhood. -/
def Nine (l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ z : Nat) : Prop :=
  z=l₁ ∨ z=l₂ ∨ z=m₁ ∨ z=m₂ ∨ z=m₃ ∨ z=m₄ ∨ z=m₅ ∨ z=r₁ ∨ z=r₂

/-- Backwards induction through the saturated left column.
    Closure under the next multiple forces a missing intermediate multiple.
    This is the finite arithmetic core, not the Hall/divisibility transport. -/
theorem saturated_impossible (l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ : Nat)
    (h₁ : l₁ < l₂) (h₂ : l₂ < m₁) (h₃ : m₁ < m₂)
    (h₄ : m₂ < m₃) (h₅ : m₃ < m₄) (h₆ : m₄ < m₅)
    (h₇ : m₅ < r₁) (h₈ : r₁ < r₂)
    (htop : r₁ = 2*m₅-l₂)
    (ha : Nine l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ (2*m₁-l₂))
    (hb : Nine l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ (2*m₂-l₂))
    (hc : Nine l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ (2*m₃-l₂))
    (hd : Nine l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ (2*m₄-l₂))
    (he : Nine l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ (l₂+3*(m₁-l₂))) : False := by
  have e₄ : 2*m₄-l₂=m₅ := by
    unfold Nine at hd
    omega
  have e₃ : 2*m₃-l₂=m₄ := by
    unfold Nine at hc
    omega
  have e₂ : 2*m₂-l₂=m₃ := by
    unfold Nine at hb
    omega
  have e₁ : 2*m₁-l₂=m₂ := by
    unfold Nine at ha
    omega
  unfold Nine at he
  omega

/-- Dropping intermediate-multiple closure is genuinely invalid. -/
theorem closure_falsifier :
    Nine 10 11 12 13 15 19 27 43 44 13 ∧
    Nine 10 11 12 13 15 19 27 43 44 15 ∧
    Nine 10 11 12 13 15 19 27 43 44 19 ∧
    Nine 10 11 12 13 15 19 27 43 44 27 ∧
    ¬ Nine 10 11 12 13 15 19 27 43 44 14 := by
  unfold Nine
  decide

/-- The pooled count alone admits a false candidate shape. -/
theorem pooled_count_falsifier : 2*10 ≤ 4*5+1 ∧
    ¬ (10 ≤ 4*2 ∧ 10 ≤ 4*3+1) := by decide

/-- Boundary capacity: the sole surviving shape passes both counts. -/
theorem capacity_boundary : 10 ≤ 5*2 ∧ 10 ≤ 5*2+1 ∧ 5+2+2<10 := by decide

#print axioms unique_deficiency
#print axioms saturated_impossible
#print axioms closure_falsifier
#print axioms pooled_count_falsifier
#print axioms capacity_boundary
end Erdos650Ten


namespace Erdos650Ten

/-- Integer crossing at a cut. For a real start x, the integer window
    (floor x, floor x + 3*N) is contained in (x,x+3*N). This lemma
    needs only the integer cut; the real-floor transport is separate. -/
def floorCross (t a : Nat) : Nat := t - t % a

theorem floorCross_spec (t a : Nat) (ha : 0 < a) :
    a ∣ floorCross t a ∧ a ∣ (floorCross t a+a) ∧
    floorCross t a ≤ t ∧ t < floorCross t a+a := by
  have hmod := Nat.mod_lt t ha
  have hdecomp := Nat.mod_add_div t a
  have hd : a ∣ floorCross t a := by
    refine ⟨t/a, ?_⟩
    unfold floorCross
    omega
  refine ⟨hd, Nat.dvd_add hd (Nat.dvd_refl a), ?_⟩
  unfold floorCross
  omega

theorem first_cut_transport (b N a : Nat) (ha : 0 < a) (haN : a ≤ N) :
    let u := floorCross (b+N) a
    a ∣ u ∧ a ∣ (u+a) ∧
    b < u ∧ u ≤ b+N ∧ b+N < u+a ∧ u+a ≤ b+2*N := by
  dsimp only
  obtain ⟨hd,he,hl,hr⟩ := floorCross_spec (b+N) a ha
  exact ⟨hd,he,by omega,hl,hr,by omega⟩

theorem second_cut_transport (b N a : Nat) (ha : 0 < a) (haN : a < N) :
    let u := floorCross (b+2*N) a
    a ∣ u ∧ a ∣ (u+a) ∧
    b+N < u ∧ u ≤ b+2*N ∧ b+2*N < u+a ∧ u+a < b+3*N := by
  dsimp only
  obtain ⟨hd,he,hl,hr⟩ := floorCross_spec (b+2*N) a ha
  exact ⟨hd,he,by omega,hl,hr,by omega⟩

/-- Transport the actual saturated first-cut grid into the old doubling
    contradiction. Every pair has a stride in the SAME Hall subset, and
    hclose is closure under its multiples in the STRICT window.
    No assumption about closure of arbitrary nine-point sets. -/
theorem saturated_grid_impossible
    (b N l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ : Nat)
    (stride : Nat → Prop)
    (h₁ : l₁ < l₂) (h₂ : l₂ < m₁) (h₃ : m₁ < m₂)
    (h₄ : m₂ < m₃) (h₅ : m₃ < m₄) (h₆ : m₄ < m₅)
    (h₇ : m₅ < r₁) (h₈ : r₁ < r₂)
    (hb : b < l₁) (hL : l₂ ≤ b+N)
    (_hM : b+N < m₁) (hMtop : m₅ ≤ b+2*N)
    (_hR : b+2*N < r₁) (_hRtop : r₂ < b+3*N)
    (hgrid : ∀ w t : Nat, (w=l₁ ∨ w=l₂) →
      (t=m₁ ∨ t=m₂ ∨ t=m₃ ∨ t=m₄ ∨ t=m₅) →
      ∃ a : Nat, stride a ∧ 0 < a ∧ a ≤ N ∧ w+a=t ∧ a ∣ w)
    (hclose : ∀ a z : Nat, stride a → a ∣ z → b < z →
      z < b+3*N → Nine l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ z) :
    False := by
  have next_in : ∀ w t : Nat, (w=l₁ ∨ w=l₂) →
      (t=m₁ ∨ t=m₂ ∨ t=m₃ ∨ t=m₄ ∨ t=m₅) →
      Nine l₁ l₂ m₁ m₂ m₃ m₄ m₅ r₁ r₂ (2*t-w) := by
    intro w t hw ht
    obtain ⟨a,ha,_hapos,haN,hstep,hd⟩ := hgrid w t hw ht
    have htw : t ≤ b+2*N := by
      rcases ht with h|h|h|h|h <;> omega
    have hw' : b < w ∧ w ≤ b+N := by
      rcases hw with h|h <;> omega
    have hlt : t+a < b+3*N := by
      -- At equality t=b+2*N, a=N and w=b+N. The other
      -- left point would produce a stride >N, forbidden by saturation.
      by_cases hn : t+a < b+3*N
      · exact hn
      · obtain ⟨a',_,_,ha'N,hs',_⟩ := hgrid l₁ t (Or.inl rfl) ht
        rcases hw with h|h <;> omega
    have hdt : a ∣ t := by
      rw [← hstep]
      exact Nat.dvd_add hd (Nat.dvd_refl a)
    have hnine := hclose a (t+a) ha (Nat.dvd_add hdt (Nat.dvd_refl a))
      (by omega) hlt
    have heq : 2*t-w = t+a := by omega
    rw [heq]
    exact hnine
  have htop₁ := next_in l₂ m₅ (Or.inr rfl)
    (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have htop₂ := next_in l₁ m₅ (Or.inl rfl)
    (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have htop : r₁ = 2*m₅-l₂ := by
    unfold Nine at htop₁ htop₂
    omega
  have ha := next_in l₂ m₁ (Or.inr rfl) (Or.inl rfl)
  have hc := next_in l₂ m₂ (Or.inr rfl) (Or.inr (Or.inl rfl))
  have hd := next_in l₂ m₃ (Or.inr rfl) (Or.inr (Or.inr (Or.inl rfl)))
  have he := next_in l₂ m₄ (Or.inr rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have e₄ : 2*m₄-l₂=m₅ := by
    unfold Nine at he
    omega
  have e₃ : 2*m₃-l₂=m₄ := by
    unfold Nine at hd
    omega
  have e₂ : 2*m₂-l₂=m₃ := by
    unfold Nine at hc
    omega
  have e₁ : 2*m₁-l₂=m₂ := by
    unfold Nine at ha
    omega
  obtain ⟨a,hs,_hapos,_,hstep,hdiv⟩ := hgrid l₂ m₁ (Or.inr rfl) (Or.inl rfl)
  have hmul : a ∣ 3*a := ⟨3, by omega⟩
  have hz := hclose a (l₂+3*a) hs (Nat.dvd_add hdiv hmul) (by omega) (by omega)
  unfold Nine at hz
  omega

/-- The strict endpoint really can remove the second crossing at a=N. -/
theorem second_cut_boundary : floorCross 30 10 = 30 ∧
    floorCross 30 10+10 = 10+3*10 := by
  decide

#print axioms floorCross_spec
#print axioms first_cut_transport
#print axioms second_cut_transport
#print axioms saturated_grid_impossible
#print axioms second_cut_boundary
end Erdos650Ten
