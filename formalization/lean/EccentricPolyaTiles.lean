import EccentricPolyaSound

namespace EccentricPolya.Trial

def Valid (s : Cell) : Prop :=
  0 < s.l ∧ s.l ≤ s.h ∧ s.h < 100000 ∧ s.a < s.b ∧
  s.b ≤ 100000-s.l ∧ s.b-s.a < 2*s.l ∧ 0 < s.k ∧ (s.k ≤ 19 ∨ s.k = 79)

instance (s : Cell) : Decidable (Valid s) := by unfold Valid; infer_instance

def Certified (s : Cell) : Prop :=
  Valid s ∧ ∃ V W : Block, s.k < V.length + W.length ∧
    Good (matrix s 0) V ∧ Good (matrix s 1) W

theorem certify {s : Cell} {V W : Block} (hv : Valid s) (hn : s.k < V.length + W.length)
    (e : check (matrix s 0) V = true) (o : check (matrix s 1) W = true) :
    Certified s :=
  ⟨hv,V,W,hn,checkSound e,checkSound o⟩

inductive Tile (k l h : Nat) : Nat → Nat → Prop where
  | leaf {a b : Nat} (c : Certified ⟨k,l,h,a,b⟩) : Tile k l h a b
  | join {a m b : Nat} (left : Tile k l h a m) (right : Tile k l h m b) : Tile k l h a b

theorem locate {k l h a b : Nat} (tile : Tile k l h a b) {x : ℝ}
    (lo : (a:ℝ) ≤ x) (hi : x ≤ b) :
    ∃ i j : Nat, (i:ℝ) ≤ x ∧ x ≤ j ∧ Certified ⟨k,l,h,i,j⟩ := by
  induction tile with
  | @leaf i j c => exact ⟨i,j,lo,hi,c⟩
  | @join i m j _ _ L R =>
    rcases le_total x (m:ℝ) with hmid | hmid
    · exact L lo hmid
    · exact R hmid hi

/-- Analytic bridge for arbitrary trial vectors. Real and imaginary
blocks are orthogonal under horizontal reflection. The two disk
containments are supplied by the caller in units of 1/200000. -/
def Variational (k : Nat) (r d μ : ℝ) : Prop :=
  ∀ (s : Cell) (V W : Block), Valid s → k = s.k →
    k < V.length + W.length →
    (s.l:ℝ) ≤ 100000*r → 100000*r ≤ s.h →
    |200000*d - ((s.a:ℝ)+s.b)| + 200000*r ≤ 2*(s.h:ℝ)+s.b-s.a →
    |200000*d - ((s.a:ℝ)+s.b)| + (2*(s.l:ℝ)+s.a-s.b) ≤ 200000*r →
    Good (matrix s 0) V → Good (matrix s 1) W →
    (1-r^2)*μ < 4*(k:ℝ)

theorem stripBound {k l h : Nat} {r d μ : ℝ}
    (cover : Tile k l h 0 (100000-l)) (law : Variational k r d μ)
    (hr : 0 < r) (hd : 0 ≤ d) (inside : d ≤ 1-r)
    (lo : (l:ℝ)^2 ≤ r^2*10000000000) (hi : r^2*10000000000 ≤ (h:ℝ)^2) :
    (1-r^2)*μ < 4*(k:ℝ) := by
  have L : (l:ℝ) ≤ 100000*r := by nlinarith [Nat.cast_nonneg (α:=ℝ) l]
  have H : 100000*r ≤ (h:ℝ) := by nlinarith [Nat.cast_nonneg (α:=ℝ) h]
  have edge : 100000*d ≤ ((100000-l:Nat):ℝ) := by
    have u : (100000:ℝ) ≤ ((100000-l:Nat):ℝ)+l := by
      exact_mod_cast (show 100000 ≤ 100000-l+l by omega)
    linarith
  obtain ⟨a,b,ha,hb,valid,V,W,dim,even,odd⟩ :=
    locate cover (show ((0:Nat):ℝ) ≤ 100000*d by simp; positivity) edge
  have shift : |200000*d - ((a:ℝ)+b)| ≤ (b:ℝ)-a := by
    rw [abs_le]
    constructor <;> linarith
  apply law ⟨k,l,h,a,b⟩ V W valid rfl dim L H _ _ even odd
  · dsimp; linarith
  · dsimp; linarith

end EccentricPolya.Trial
#print axioms EccentricPolya.Trial.stripBound

