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
    (h15 : 2*p5 ≤ 3*n) (h16 : 3*n < 2*p6)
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
end Erdos650Saturated
