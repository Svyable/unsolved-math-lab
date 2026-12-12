/- Candidate: the mathematical argument has been reviewed, but this file has not completed a Lean check. See ../README.md. -/
import Init

set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos650Pure

@[irreducible] def Closed (n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q : Int) : Prop :=
  q ≤ 0 ∨ 3*n ≤ q ∨ q=p0 ∨ q=p1 ∨ q=p2 ∨ q=p3 ∨ q=p4 ∨ q=p5 ∨
    q=p6 ∨ q=p7 ∨ q=p8 ∨ q=p9 ∨ q=p10 ∨ q=p11

/-- Pure successor closure forbids both saturated crossing grids. No
distinct-gap hypothesis or upper-grid gap bound is needed. -/
theorem pure_saturated_impossible (n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Int)
    (h0 : 0 < p0) (h1 : p11 < 3*n)
    (h2 : p0 < p1) (h3 : p1 < p2) (h4 : p2 < p3) (h5 : p3 < p4)
    (h6 : p4 < p5) (h7 : p5 < p6) (h8 : p6 < p7)
    (h9 : p7 < p8) (h10 : p8 < p9) (h11 : p9 < p10) (h12 : p10 < p11)
    (h13 : p3 ≤ n) (h14 : n < p4)
    (h17 : p7 ≤ 2*n) (h18 : 2*n < p8)
    (lowgap : p5-p0 ≤ n)
    (left : ∀ u, u=p0 ∨ u=p1 ∨ u=p2 ∨ u=p3 →
      ∀ v, v=p4 ∨ v=p5 →
        Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 (2*v-u))
    (right : ∀ u, u=p6 ∨ u=p7 →
      ∀ v, v=p8 ∨ v=p9 ∨ v=p10 ∨ v=p11 →
        Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 (2*v-u)) : False := by
  have middle (q : Int)
      (hc : Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q)
      (hlo : p4 < q) (hhi : q < 3*n) :
      q=p5 ∨ q=p6 ∨ q=p7 ∨ q=p8 ∨ q=p9 ∨ q=p10 ∨ q=p11 := by
    unfold Closed at hc
    omega
  have upper (q : Int)
      (hc : Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q)
      (hlo : p9 < q) (hhi : q < 3*n) : q=p10 ∨ q=p11 := by
    unfold Closed at hc
    omega
  have last (q : Int)
      (hc : Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q)
      (hlo : p10 < q) (hhi : q < 3*n) : q=p11 := by
    unfold Closed at hc
    omega
  have gap10 (q : Int)
      (hc : Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q)
      (hlo : p9 < q) (hhi : q < p10) : False := by
    unfold Closed at hc
    omega
  have gap11 (q : Int)
      (hc : Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q)
      (hlo : p10 < q) (hhi : q < p11) : False := by
    unfold Closed at hc
    omega
  have middle10 (q : Int)
      (hc : Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 q)
      (hlo : p9 < q) (hhi : q < p11) : q=p10 := by
    unfold Closed at hc
    omega
  let q0 := 2*p4-p0
  let q1 := 2*p4-p1
  let q2 := 2*p4-p2
  let q3 := 2*p4-p3
  let t := 2*(p5-p4)
  have tq : 0 < t := by dsimp [t]; omega
  have ord : q3 < q2 ∧ q2 < q1 ∧ q1 < q0 := by
    dsimp [q0,q1,q2,q3]
    omega
  have translated (u : Int) (hu : u=p0 ∨ u=p1 ∨ u=p2 ∨ u=p3) :
      Closed n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 ((2*p4-u)+t) := by
    have he : (2*p4-u)+t = 2*p5-u := by dsimp [t]; omega
    rw [he]
    exact left u hu p5 (Or.inr rfl)
  have hi : q0+t < 3*n ∧ q0 < 3*n ∧ q1 < 3*n ∧ q2 < 3*n ∧ q3 < 3*n := by
    dsimp [q0,q1,q2,q3,t]
    omega
  have lo : p4 < q3 ∧ p4 < q2 ∧ p4 < q1 ∧ p4 < q0 := by
    dsimp [q0,q1,q2,q3]
    omega
  have mem0 := middle q0 (left p0 (Or.inl rfl) p4 (Or.inl rfl)) lo.2.2.2 hi.2.1
  have mem1 := middle q1 (left p1 (Or.inr (Or.inl rfl)) p4 (Or.inl rfl)) lo.2.2.1 hi.2.2.1
  have mem2 := middle q2 (left p2 (Or.inr (Or.inr (Or.inl rfl))) p4 (Or.inl rfl)) lo.2.1 hi.2.2.2.1
  have mem3 := middle q3 (left p3 (Or.inr (Or.inr (Or.inr rfl))) p4 (Or.inl rfl)) lo.1 hi.2.2.2.2
  have rank3 : p5 ≤ q3 := by
    clear mem0 mem1 mem2
    omega
  have rank2 : p6 ≤ q2 := by
    clear mem0 mem1 mem3
    omega
  have rank1 : p7 ≤ q1 := by
    clear mem0 mem2 mem3
    omega
  have rank0 : p8 ≤ q0 := by
    clear mem1 mem2 mem3
    omega
  have after5 : p5 < q3 := by
    clear mem0 mem1 mem2 mem3
    dsimp [q0,q3] at rank0 ⊢
    omega
  have rank3' : p6 ≤ q3 := by
    clear mem0 mem1 mem2
    omega
  have rank2' : p7 ≤ q2 := by
    clear mem0 mem1 mem3
    omega
  have rank1' : p8 ≤ q1 := by
    clear mem0 mem2 mem3
    omega
  have rank0' : p9 ≤ q0 := by
    clear mem1 mem2 mem3
    omega
  have top : q0+t ≤ p11 := by
    clear mem0 mem1 mem2 mem3
    have hm := middle (q0+t) (translated p0 (Or.inl rfl)) (by omega) hi.1
    omega
  have cases0 : q0=p9 ∨ q0=p10 := by
    clear mem1 mem2 mem3
    omega
  have height (i j : Int) (hi' : p0 ≤ i) (hj' : j ≤ n) :
      2*(2*p4-i)-(2*p4-j) < 3*n := by
    clear mem0 mem1 mem2 mem3 cases0
    omega
  rcases cases0 with case9 | case10
  · have pack1 : q1=p8 := by
      clear mem0 mem2 mem3
      omega
    have pack2 : q2=p7 := by
      clear mem0 mem1 mem3
      omega
    have pack3 : q3=p6 := by
      clear mem0 mem1 mem2
      omega
    clear mem0 mem1 mem2 mem3
    have small0 : 2*p9-p6 < 3*n := by
      have hh := height p0 p3 (by omega) (by omega)
      change 2*q0-q3 < 3*n at hh
      omega
    have small1 : 2*p9-p7 < 3*n := by
      have hh := height p0 p2 (by omega) (by omega)
      change 2*q0-q2 < 3*n at hh
      omega
    have eu0 := upper (2*p9-p6) (right p6 (Or.inl rfl) p9 (Or.inr (Or.inl rfl))) (by omega) small0
    have eu1 := upper (2*p9-p7) (right p7 (Or.inr rfl) p9 (Or.inr (Or.inl rfl))) (by omega) small1
    have ends : 2*p9-p7=p10 ∧ 2*p9-p6=p11 := by omega
    clear eu0 eu1
    have etop := upper (q0+t) (translated p0 (Or.inl rfl)) (by omega) hi.1
    rcases etop with etop10 | etop11
    · exact gap10 (q1+t) (translated p1 (Or.inr (Or.inl rfl))) (by omega) (by omega)
    · have e1 := middle10 (q1+t) (translated p1 (Or.inr (Or.inl rfl))) (by omega) (by omega)
      have e2 := middle10 (q2+t) (translated p2 (Or.inr (Or.inr (Or.inl rfl)))) (by omega) (by omega)
      omega
  · have bot : q3=p6 ∨ q3=p7 := by
      clear mem0
      have up1 : q1 ≤ p9 := by
        clear mem2 mem3
        omega
      have up2 : q2 ≤ p8 := by
        clear mem1 mem3
        omega
      clear mem1 mem2
      omega
    clear mem0 mem1 mem2 mem3
    have small : 2*p10-q3 < 3*n := by
      have hh := height p0 p3 (by omega) (by omega)
      change 2*q0-q3 < 3*n at hh
      omega
    have eref := last (2*p10-q3) (right q3 bot p10 (Or.inr (Or.inr (Or.inl rfl)))) (by omega) small
    have etop := last (q0+t) (translated p0 (Or.inl rfl)) (by omega) hi.1
    exact gap11 (q1+t) (translated p1 (Or.inr (Or.inl rfl))) (by omega) (by omega)

#print axioms pure_saturated_impossible

end Erdos650Pure


set_option warningAsError true
namespace Erdos650Pure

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


/-- Full actual crossing grids at the two cuts cannot be carried by a twelve-mark
4-4-4 neighborhood. Every closure input is derived from divisibility here. -/
theorem actual_saturated_impossible
    (S : Int → Prop) (k n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Int)
    (h0 : 0 < p0) (h1 : p11 < 3*n)
    (h2 : p0 < p1) (h3 : p1 < p2) (h4 : p2 < p3) (h5 : p3 < p4)
    (h6 : p4 < p5) (h7 : p5 < p6) (h8 : p6 < p7)
    (h9 : p7 < p8) (h10 : p8 < p9) (h11 : p9 < p10) (h12 : p10 < p11)
    (h13 : p3 ≤ n) (h14 : n < p4)
    (h17 : p7 ≤ 2*n) (h18 : 2*n < p8)
    (complete : Complete S k n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11)
    (left : ∀ u, u=p0 ∨ u=p1 ∨ u=p2 ∨ u=p3 →
      ∀ v, v=p4 ∨ v=p5 → ActualPair S k n u v)
    (right : ∀ u, u=p6 ∨ u=p7 →
      ∀ v, v=p8 ∨ v=p9 ∨ v=p10 ∨ v=p11 → ActualPair S k n u v) : False := by
  have cls := actual_pair_closed S k n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  exact pure_saturated_impossible n p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h17 h18
    (left p0 (Or.inl rfl) p5 (Or.inr rfl)).2.1
    (fun u hu v hv => cls u v complete (left u hu v hv))
    (fun u hu v hv => cls u v complete (right u hu v hv))

theorem excluded_endpoints :
    Closed 5 1 2 3 4 6 7 8 9 11 12 13 14 0 ∧
    Closed 5 1 2 3 4 6 7 8 9 11 12 13 14 15 := by
  unfold Closed
  decide

#print axioms actual_pair_closed
#print axioms actual_saturated_impossible
#print axioms excluded_endpoints
end Erdos650Pure


set_option warningAsError true
namespace Erdos650FiberRemainder

def excess : List Nat → Nat
  | [] => 0
  | a :: as => (a-1) + excess as

def collisions : List Nat → Nat
  | [] => 0
  | a :: as => a*(a-1) + collisions as

def capacity : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 6
  | 3 => 12
  | 4 => 14
  | _ => 18

private theorem capacity_step (a b : Nat) (ha : a ≤ 4) (hb : (a-1)+b ≤ 5) :
    a*(a-1) + capacity b ≤ capacity ((a-1)+b) := by
  have casesa : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  have casesb : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 := by omega
  rcases casesa with rfl | rfl | rfl | rfl | rfl <;>
    rcases casesb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [capacity] at *

/-- A difference fiber has size at most four. Five excess cells can pay for
at most eighteen ordered collisions, improving the coarse bound twenty. -/
theorem collision_capacity (E : List Nat) (he : ∀ a ∈ E, a ≤ 4)
    (hb : excess E ≤ 5) : collisions E ≤ capacity (excess E) := by
  revert he hb
  induction E with
  | nil =>
    intro _ _
    decide
  | cons a as ih =>
    intro he hb
    have ha : a ≤ 4 := he a (by simp)
    have has : ∀ b ∈ as, b ≤ 4 := by
      intro b h
      exact he b (by simp [h])
    have htail : excess as ≤ 5 := by
      simp only [excess] at hb
      omega
    have hh := ih has htail
    have hs := capacity_step a (excess as) ha hb
    simp only [collisions, excess]
    omega

theorem five_excess_eighteen (E : List Nat) (he : ∀ a ∈ E, a ≤ 4)
    (hb : excess E ≤ 5) : collisions E ≤ 18 := by
  have hh := collision_capacity E he hb
  have hc : capacity (excess E) ≤ 18 := by
    have hcases : excess E=0 ∨ excess E=1 ∨ excess E=2 ∨ excess E=3 ∨
      excess E=4 ∨ excess E=5 := by omega
    rcases hcases with h | h | h | h | h | h <;> simp [capacity, h]
  omega

/-- Once geometry excludes simultaneous saturation of the two eight-slot cuts,
the balanced thirteen-row profile contradicts the exact difference-fiber budget. -/
theorem balanced_thirteen_impossible (P Q C : Nat) (E : List Nat)
    (hstrict : P+Q ≤ 15) (hrows : 26 ≤ P+Q+C)
    (he : ∀ a ∈ E, a ≤ 4)
    (hexcess : excess E ≤ 16-C)
    (hlower : 4*C ≤ collisions E + 24) : False := by
  have hc : 11 ≤ C := by omega
  have hb : excess E ≤ 5 := by omega
  have hh := five_excess_eighteen E he hb
  omega

theorem sharp_five : excess [4,3] = 5 ∧ collisions [4,3] = 18 := by decide

theorem four_midpoint_budget (c t : Nat) (hc : 11 ≤ c)
    (h : 4*c ≤ t+24) : 20 ≤ t := by omega

#print axioms collision_capacity
#print axioms five_excess_eighteen
#print axioms balanced_thirteen_impossible
#print axioms sharp_five
#print axioms four_midpoint_budget
end Erdos650FiberRemainder
