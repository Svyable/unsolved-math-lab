import ReflectionCuts650
import Lean.Elab.Tactic.RCases

set_option warningAsError true

set_option maxHeartbeats 3000000

namespace Erdos650ReflectionSaturation

def In4 (x a b c d : Nat) : Prop := x = a ∨ x = b ∨ x = c ∨ x = d

private theorem in4_bounds (x a b c d : Nat)
    (h : a < b ∧ b < c ∧ c < d) (hx : In4 x a b c d) :
    a ≤ x ∧ x ≤ d := by
  unfold In4 at hx
  omega

private theorem four_extremes (x0 x1 x2 x3 a b c d : Nat)
    (hx : x0 < x1 ∧ x1 < x2 ∧ x2 < x3)
    (hy : a < b ∧ b < c ∧ c < d)
    (h0 : In4 x0 a b c d) (h1 : In4 x1 a b c d)
    (h2 : In4 x2 a b c d) (h3 : In4 x3 a b c d) :
    x0 = a ∧ x3 = d := by
  unfold In4 at h0 h1 h2 h3
  omega

private theorem four_not_three (x0 x1 x2 x3 a b c : Nat)
    (hx : x0 < x1 ∧ x1 < x2 ∧ x2 < x3)
    (h0 : x0 = a ∨ x0 = b ∨ x0 = c)
    (h1 : x1 = a ∨ x1 = b ∨ x1 = c)
    (h2 : x2 = a ∨ x2 = b ∨ x2 = c)
    (h3 : x3 = a ∨ x3 = b ∨ x3 = c) : False := by
  omega

/-- The compact reflection obstruction. Three actual one-step reflection
closures, together with two strict spans, exclude the saturated four/two/two/four
configuration. No distinct-stride hypothesis or solver verdict is used. -/
theorem saturation_obstruction
    (l0 l1 l2 l3 a b c d r0 r1 r2 r3 : Nat)
    (hl : l0 < l1 ∧ l1 < l2 ∧ l2 < l3)
    (hm : l3 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < r0)
    (hr : r0 < r1 ∧ r1 < r2 ∧ r2 < r3)
    (hspanL : l3+b < l0+r0)
    (hspanR : l3+r3 < c+r0)
    (hA : ∀ x, In4 x l0 l1 l2 l3 →
      ∃ y, (In4 y r0 r1 r2 r3 ∨ y = b ∨ y = c ∨ y = d) ∧ 2*a = x+y)
    (hB : ∀ x, In4 x l0 l1 l2 l3 →
      ∃ y, (In4 y r0 r1 r2 r3 ∨ y = c ∨ y = d) ∧ 2*b = x+y)
    (hD : ∀ y, In4 y r0 r1 r2 r3 →
      ∃ x, (In4 x l0 l1 l2 l3 ∨ x = a ∨ x = b ∨ x = c) ∧ 2*d = y+x) :
    False := by
  have L0 : In4 l0 l0 l1 l2 l3 := Or.inl rfl
  have L1 : In4 l1 l0 l1 l2 l3 := Or.inr (Or.inl rfl)
  have L2 : In4 l2 l0 l1 l2 l3 := Or.inr (Or.inr (Or.inl rfl))
  have L3 : In4 l3 l0 l1 l2 l3 := Or.inr (Or.inr (Or.inr rfl))
  have R0 : In4 r0 r0 r1 r2 r3 := Or.inl rfl
  have R1 : In4 r1 r0 r1 r2 r3 := Or.inr (Or.inl rfl)
  have R2 : In4 r2 r0 r1 r2 r3 := Or.inr (Or.inr (Or.inl rfl))
  have R3 : In4 r3 r0 r1 r2 r3 := Or.inr (Or.inr (Or.inr rfl))
  have lb (x) (hx : In4 x l0 l1 l2 l3) : l0 ≤ x ∧ x ≤ l3 :=
    in4_bounds x l0 l1 l2 l3 hl hx
  have rb (x) (hx : In4 x r0 r1 r2 r3) : r0 ≤ x ∧ x ≤ r3 :=
    in4_bounds x r0 r1 r2 r3 hr hx

  have a_expand (x) (hx : In4 x l0 l1 l2 l3) :
      2*a = x+b ∨ 2*a = x+c ∨ 2*a = x+d ∨
      2*a = x+r0 ∨ 2*a = x+r1 ∨ 2*a = x+r2 ∨ 2*a = x+r3 := by
    obtain ⟨y,hy,he⟩ := hA x hx
    unfold In4 at hy
    omega
  have d_expand (y) (hy : In4 y r0 r1 r2 r3) :
      2*d = y+l0 ∨ 2*d = y+l1 ∨ 2*d = y+l2 ∨ 2*d = y+l3 ∨
      2*d = y+a ∨ 2*d = y+b ∨ 2*d = y+c := by
    obtain ⟨x,hx,he⟩ := hD y hy
    unfold In4 at hx
    omega
  have omitA := Erdos650ReflectionCuts.lower_reflection_omits_second
    l0 l1 l2 l3 a b c d r0 r1 r2 r3 hl (by omega) hr hspanL
    (a_expand l0 L0) (a_expand l1 L1) (a_expand l2 L2) (a_expand l3 L3)
  have omitD := Erdos650ReflectionCuts.upper_reflection_omits_first
    l0 l1 l2 l3 a b c d r0 r1 r2 r3 hl (by omega) hr hspanR
    (d_expand r0 R0) (d_expand r1 R1) (d_expand r2 R2) (d_expand r3 R3)
  have A (x) (hx : In4 x l0 l1 l2 l3) :
      ∃ y, (In4 y r0 r1 r2 r3 ∨ y = c ∨ y = d) ∧ 2*a = x+y := by
    obtain ⟨y,hy,he⟩ := hA x hx
    refine ⟨y,?_,he⟩
    rcases hy with h | h | h | h
    · exact Or.inl h
    · subst y
      unfold In4 at hx
      omega
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have D (y) (hy : In4 y r0 r1 r2 r3) :
      ∃ x, (In4 x l0 l1 l2 l3 ∨ x = a ∨ x = b) ∧ 2*d = y+x := by
    obtain ⟨x,hx,he⟩ := hD y hy
    refine ⟨x,?_,he⟩
    rcases hx with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · subst x
      unfold In4 at hy
      omega

  let t := 2*d-2*b
  let s := 2*d-2*a
  let e := 2*d-c
  have ht : 2*d = 2*b+t := by dsimp [t]; omega
  have hs : 2*d = 2*a+s := by dsimp [s]; omega
  have he : 2*d = c+e := by dsimp [e]; omega
  have hts : t < s := by omega
  have htail : a < b ∧ b < d ∧ d < e := by omega

  have tails (z q : Nat) (hz : 2*d = 2*z+q)
      (hZ : ∀ x, In4 x l0 l1 l2 l3 →
        ∃ y, (In4 y r0 r1 r2 r3 ∨ y = c ∨ y = d) ∧ 2*z = x+y)
      (x : Nat) (hx : In4 x l0 l1 l2 l3) :
      In4 (x+q) l0 l1 l2 l3 ∨ In4 (x+q) a b d e := by
    obtain ⟨y,hy,hzxy⟩ := hZ x hx
    rcases hy with hy | hy | hy
    · obtain ⟨u,hu,hdyu⟩ := D y hy
      have eq : x+q = u := by omega
      rw [eq]
      rcases hu with hu | hu | hu
      · exact Or.inl hu
      · subst u
        exact Or.inr (Or.inl rfl)
      · subst u
        exact Or.inr (Or.inr (Or.inl rfl))
    · subst y
      right
      unfold In4
      omega
    · subst y
      right
      unfold In4
      omega

  have tspan : l0+t ≤ l3 := by
    suffices hn : ¬ l3 < l0+t by omega
    intro h
    have small (q : Nat) (hq : t ≤ q)
        (hqtail : ∀ x, In4 x l0 l1 l2 l3 →
          In4 (x+q) l0 l1 l2 l3 ∨ In4 (x+q) a b d e)
        (x : Nat) (hx : In4 x l0 l1 l2 l3) :
        In4 (x+q) a b d e := by
      rcases hqtail x hx with hh | hh
      · have hx' := lb x hx
        have hh' := lb (x+q) hh
        omega
      · exact hh
    have tmin := (four_extremes (l0+t) (l1+t) (l2+t) (l3+t) a b d e
      (by omega) htail
      (small t (by omega) (tails b t ht hB) l0 L0)
      (small t (by omega) (tails b t ht hB) l1 L1)
      (small t (by omega) (tails b t ht hB) l2 L2)
      (small t (by omega) (tails b t ht hB) l3 L3)).1
    have smin := (four_extremes (l0+s) (l1+s) (l2+s) (l3+s) a b d e
      (by omega) htail
      (small s (by omega) (tails a s hs A) l0 L0)
      (small s (by omega) (tails a s hs A) l1 L1)
      (small s (by omega) (tails a s hs A) l2 L2)
      (small s (by omega) (tails a s hs A) l3 L3)).1
    omega

  have dbound : 2*d < r0+b := by omega
  have D' (y) (hy : In4 y r0 r1 r2 r3) :
      ∃ x, (In4 x l0 l1 l2 l3 ∨ x = a) ∧ 2*d = y+x := by
    obtain ⟨x,hx,heq⟩ := D y hy
    refine ⟨x,?_,heq⟩
    rcases hx with hx | hx | hx
    · exact Or.inl hx
    · exact Or.inr hx
    · have hb := rb y hy
      omega
  have back (y) (hy : In4 y r0 r1 r2 r3) :
      (∃ u, In4 u r0 r1 r2 r3 ∧ y = u+s) ∨
      y = a+s ∨ y = c+s ∨ y = d+s := by
    obtain ⟨x,hx,hdyx⟩ := D' y hy
    rcases hx with hx | hx
    · obtain ⟨u,hu,haxu⟩ := A x hx
      have hys : y = u+s := by omega
      rcases hu with hu | hu | hu
      · exact Or.inl ⟨u,hu,hys⟩
      · right; right; left
        omega
      · right; right; right
        omega
    · right; left
      omega
  have sspan : r0+s ≤ r3 := by
    suffices hn : ¬ r3 < r0+s by omega
    intro h
    have small (y) (hy : In4 y r0 r1 r2 r3) :
        y = a+s ∨ y = c+s ∨ y = d+s := by
      rcases back y hy with hh | hh
      · obtain ⟨u,hu,heq⟩ := hh
        have hy' := rb y hy
        have hu' := rb u hu
        omega
      · exact hh
    exact four_not_three r0 r1 r2 r3 (a+s) (c+s) (d+s) hr
      (small r0 R0) (small r1 R1) (small r2 R2) (small r3 R3)

  have ahead : l3+d < 2*a := by omega
  have A' (x) (hx : In4 x l0 l1 l2 l3) :
      ∃ y, In4 y r0 r1 r2 r3 ∧ 2*a = x+y := by
    obtain ⟨y,hy,heq⟩ := A x hx
    refine ⟨y,?_,heq⟩
    rcases hy with hy | hy | hy
    · exact hy
    · have hx' := lb x hx
      omega
    · have hx' := lb x hx
      omega
  obtain ⟨y0,hy0,he0⟩ := A' l0 L0
  obtain ⟨y1,hy1,he1⟩ := A' l1 L1
  obtain ⟨y2,hy2,he2⟩ := A' l2 L2
  obtain ⟨y3,hy3,he3⟩ := A' l3 L3
  have hmax := (four_extremes y3 y2 y1 y0 r0 r1 r2 r3
    (by omega) hr hy3 hy2 hy1 hy0).2
  obtain ⟨z,hz,hbz⟩ := hB l0 L0
  have hzmax : z ≤ r3 := by
    rcases hz with hz | hz | hz
    · exact (rb z hz).2
    · omega
    · omega
  omega

#print axioms saturation_obstruction

end Erdos650ReflectionSaturation

