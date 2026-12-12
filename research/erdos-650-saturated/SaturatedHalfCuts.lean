import Lean

set_option warningAsError true
set_option maxHeartbeats 6000000
namespace Erdos650Saturated

def Closed (n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q : Int) : Prop :=
  q ≤ 0 ∨ 3*n ≤ q ∨ q=p0 ∨ q=p1 ∨ q=p2 ∨ q=p3 ∨ q=p4 ∨ q=p5 ∨
    q=p6 ∨ q=p7 ∨ q=p8 ∨ q=p9 ∨ q=p10 ∨ q=p11

/-- A doubly saturated 4-by-2 half-cut profile cannot be closed under its actual
progressions. This theorem uses only the displayed linear consequences. -/
theorem saturated_impossible (n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Int)
    (h0 : 0 < p0) (h1 : p11 < 3*n)
    (h2 : p0 < p1) (h3 : p1 < p2) (h4 : p2 < p3) (h5 : p3 < p4)
    (h6 : p4 < p5) (h7 : p5 < p6) (h8 : p6 < p7)
    (h9 : p7 < p8) (h10 : p8 < p9) (h11 : p9 < p10) (h12 : p10 < p11)
    (h13 : p3 ≤ n) (h14 : n < p4)
    (_h15 : 2*p5 ≤ 3*n) (h16 : 3*n < 2*p6)
    (h17 : p7 ≤ 2*n) (h18 : 2*n < p8)
    (h20 : Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 (2*p4-p0))
    (h21 : p5-p0 ≤ n)
    (h22 : Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 (2*p5-p0))
    (h24 : Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 (2*p4-p1))
    (h28 : Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 (2*p4-p2))
    (h32 : Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 (2*p4-p3))
    (h66 : Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 (2*p9-p6))
    (h69 : p11-p6 ≤ n)
    (h74 : Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 (2*p9-p7))
    (h76 : Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 (2*p10-p7))
    (h96 : p10-p6 ≠ p11-p7) : False := by
  have bounds : 0 < n ∧ p4 ≤ 2*n ∧ p0 < p4 ∧ p3 < p4 := by
    clear h20 h22 h24 h28 h32 h66 h74 h76
    omega
  have upper : 3*n ≤ 2*p9-p6 := by
    clear h20 h22 h24 h28 h32 h76
    unfold Closed at h66 h74
    omega
  have mem0 : 2*p4-p0=p5 ∨ 2*p4-p0=p6 ∨ 2*p4-p0=p7 ∨
      2*p4-p0=p8 ∨ 2*p4-p0=p9 ∨ 2*p4-p0=p10 ∨ 2*p4-p0=p11 := by
    clear h22 h24 h28 h32 h66 h74 h76
    unfold Closed at h20
    omega
  have mem1 : 2*p4-p1=p5 ∨ 2*p4-p1=p6 ∨ 2*p4-p1=p7 ∨
      2*p4-p1=p8 ∨ 2*p4-p1=p9 ∨ 2*p4-p1=p10 ∨ 2*p4-p1=p11 := by
    clear h20 h22 h28 h32 h66 h74 h76 mem0
    unfold Closed at h24
    omega
  have mem2 : 2*p4-p2=p5 ∨ 2*p4-p2=p6 ∨ 2*p4-p2=p7 ∨
      2*p4-p2=p8 ∨ 2*p4-p2=p9 ∨ 2*p4-p2=p10 ∨ 2*p4-p2=p11 := by
    clear h20 h22 h24 h32 h66 h74 h76 mem0 mem1
    unfold Closed at h28
    omega
  have mem3 : 2*p4-p3=p5 ∨ 2*p4-p3=p6 ∨ 2*p4-p3=p7 ∨
      2*p4-p3=p8 ∨ 2*p4-p3=p9 ∨ 2*p4-p3=p10 ∨ 2*p4-p3=p11 := by
    clear h20 h22 h24 h28 h66 h74 h76 mem0 mem1 mem2
    unfold Closed at h32
    omega
  have memtop : 2*p5-p0=p6 ∨ 2*p5-p0=p7 ∨ 2*p5-p0=p8 ∨
      2*p5-p0=p9 ∨ 2*p5-p0=p10 ∨ 2*p5-p0=p11 := by
    clear h20 h24 h28 h32 h66 h74 h76 mem0 mem1 mem2 mem3
    unfold Closed at h22
    omega
  clear h20 h22 h24 h28 h32 h66 h74
  have fourth : p8 ≤ 2*p4-p0 := by
    clear memtop h76
    omega
  have first : p5 < 2*p4-p3 := by
    clear mem0 mem1 mem2 mem3 memtop h76
    omega
  have top_right : p9 < 2*p4-p0 := by
    clear h76
    omega
  have top_eq : 2*p4-p0=p10 ∧ 2*p5-p0=p11 := by
    clear mem1 mem2 mem3 h76
    omega
  have upper2 : 3*n ≤ 2*p10-p7 := by
    clear mem0 mem1 mem2 mem3 memtop
    unfold Closed at h76
    omega
  clear h76
  omega

#print axioms saturated_impossible

def IsMark (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q : Int) : Prop :=
  q=p0 ∨ q=p1 ∨ q=p2 ∨ q=p3 ∨ q=p4 ∨ q=p5 ∨
    q=p6 ∨ q=p7 ∨ q=p8 ∨ q=p9 ∨ q=p10 ∨ q=p11

/-- Every in-window multiple of an actual stride is in the displayed neighborhood. -/
def Complete (S : Int → Prop) (k n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Int) : Prop :=
  ∀ a, S a → ∀ q, 0 < q → q < 3*n → a ∣ k+q →
    IsMark p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q

/-- The gap is an actual stride, and the left mark is one of its multiples. -/
def ActualPair (S : Int → Prop) (k n u v : Int) : Prop :=
  0 < v-u ∧ v-u ≤ n ∧ S (v-u) ∧ (v-u) ∣ k+u

theorem actual_pair_closed
    (S : Int → Prop) (k n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 u v : Int)
    (hc : Complete S k n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11)
    (hp : ActualPair S k n u v) :
    Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 (2*v-u) := by
  unfold Closed
  by_cases hlo : 2*v-u ≤ 0
  · exact Or.inl hlo
  by_cases hhi : 3*n ≤ 2*v-u
  · exact Or.inr (Or.inl hhi)
  apply Or.inr
  apply Or.inr
  have hd : (v-u) ∣ k+(2*v-u) := by
    have hh := Int.dvd_add (Int.dvd_add hp.2.2.2 (Int.dvd_refl (v-u))) (Int.dvd_refl (v-u))
    have he : k+u+(v-u)+(v-u) = k+(2*v-u) := by omega
    rw [he] at hh
    exact hh
  exact hc (v-u) hp.2.2.1 (2*v-u) (by omega) (by omega) hd

/-- Two different left marks at the same cut cannot have the same actual crossing gap. -/
theorem crossing_gap_ne (k c u v u' v' : Int)
    (hu : u < u') (hc : u' ≤ c) (hv : c < v)
    (hd : (v-u) ∣ k+u) (hd' : (v'-u') ∣ k+u') :
    v-u ≠ v'-u' := by
  intro he
  rw [← he] at hd'
  have hh := Int.dvd_sub hd' hd
  have heq : (k+u')-(k+u) = u'-u := by omega
  rw [heq] at hh
  have hle := Int.le_of_dvd (show 0 < u'-u by omega) hh
  omega

/-- Actual divisibility and complete neighborhood closure imply the finite obstruction.
The four-by-two and two-by-four crossing grids cannot both be full. -/
theorem actual_saturated_impossible
    (S : Int → Prop) (k n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Int)
    (h0 : 0 < p0) (h1 : p11 < 3*n)
    (h2 : p0 < p1) (h3 : p1 < p2) (h4 : p2 < p3) (h5 : p3 < p4)
    (h6 : p4 < p5) (h7 : p5 < p6) (h8 : p6 < p7)
    (h9 : p7 < p8) (h10 : p8 < p9) (h11 : p9 < p10) (h12 : p10 < p11)
    (h13 : p3 ≤ n) (h14 : n < p4)
    (h15 : 2*p5 ≤ 3*n) (h16 : 3*n < 2*p6)
    (h17 : p7 ≤ 2*n) (h18 : 2*n < p8)
    (complete : Complete S k n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11)
    (left : ∀ u, u=p0 ∨ u=p1 ∨ u=p2 ∨ u=p3 →
      ∀ v, v=p4 ∨ v=p5 → ActualPair S k n u v)
    (right : ∀ u, u=p6 ∨ u=p7 →
      ∀ v, v=p8 ∨ v=p9 ∨ v=p10 ∨ v=p11 → ActualPair S k n u v) : False := by
  have l00 := left p0 (Or.inl rfl) p4 (Or.inl rfl)
  have l01 := left p0 (Or.inl rfl) p5 (Or.inr rfl)
  have l10 := left p1 (Or.inr (Or.inl rfl)) p4 (Or.inl rfl)
  have l20 := left p2 (Or.inr (Or.inr (Or.inl rfl))) p4 (Or.inl rfl)
  have l30 := left p3 (Or.inr (Or.inr (Or.inr rfl))) p4 (Or.inl rfl)
  have r01 := right p6 (Or.inl rfl) p9 (Or.inr (Or.inl rfl))
  have r02 := right p6 (Or.inl rfl) p10 (Or.inr (Or.inr (Or.inl rfl)))
  have r03 := right p6 (Or.inl rfl) p11 (Or.inr (Or.inr (Or.inr rfl)))
  have r11 := right p7 (Or.inr rfl) p9 (Or.inr (Or.inl rfl))
  have r12 := right p7 (Or.inr rfl) p10 (Or.inr (Or.inr (Or.inl rfl)))
  have r13 := right p7 (Or.inr rfl) p11 (Or.inr (Or.inr (Or.inr rfl)))
  have cls := actual_pair_closed S k n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  exact saturated_impossible n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
    (cls p0 p4 complete l00) l01.2.1
    (cls p0 p5 complete l01) (cls p1 p4 complete l10)
    (cls p2 p4 complete l20) (cls p3 p4 complete l30)
    (cls p6 p9 complete r01) r03.2.1
    (cls p7 p9 complete r11) (cls p7 p10 complete r12)
    (crossing_gap_ne k (2*n) p6 p10 p7 p11 h8 h17 (by omega) r02.2.2.2 r13.2.2.2)

#print axioms actual_pair_closed
#print axioms crossing_gap_ne
#print axioms actual_saturated_impossible

end Erdos650Saturated
