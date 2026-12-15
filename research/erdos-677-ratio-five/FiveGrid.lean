import FiveWidth
namespace Seven.Gap
set_option maxHeartbeats 4000000

/-- Row i of the earlier block and column j of the later block.
Indices are one-based, with rows 2 and 6 and columns 1 through 7. -/
def cell (n m i j : Nat) := Nat.gcd (Nat.gcd (denominator n m) (n+i)) (m+j)

private theorem later {n m : Nat} (c : Five n m) : denominator n m ∣ M m 7 := by
  rw [c.collision]
  apply Nat.dvd_trans (dividesPair c)
  have u := (universal n 7 _).mp (Nat.dvd_refl (M n 7))
  exact Nat.lcm_dvd (u 2 (by decide) (by decide)) (u 6 (by decide) (by decide))

/-- Exact LCM characterization of the fourteen cells. -/
theorem grid {n m : Nat} (c : Five n m) (w : Nat) :
    denominator n m ∣ w ↔ ∀ i j : Nat, i=2 ∨ i=6 → 1 ≤ j → j ≤ 7 → cell n m i j ∣ w := by
  constructor
  · intro h i j _ _ _
    exact Nat.dvd_trans (Nat.gcd_dvd_left ..) (Nat.dvd_trans (Nat.gcd_dvd_left ..) h)
  intro h
  have pos (k : Nat) : 0 < M m k := by
    induction k with
    | zero => exact Nat.zero_lt_one
    | succ k ih => exact Nat.lcm_pos ih (by omega)
  have row (i : Nat) (hi : i=2 ∨ i=6) : Nat.gcd (denominator n m) (n+i) ∣ w := by
    obtain ⟨v,hv⟩ := Nat.dvd_trans (Nat.gcd_dvd_left (denominator n m) (n+i)) (later c)
    have hp := pos 7
    rw [hv] at hp
    apply Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_mul_pos_left hp)
    rw [← hv]
    apply (universal m 7 _).mpr
    intro j hj hk
    have hd := (universal m 7 _).mp (Nat.dvd_refl (M m 7)) j hj hk
    rw [hv, ← Nat.dvd_gcd_mul_iff_dvd_mul, Nat.gcd_comm] at hd
    exact Nat.dvd_trans hd (Nat.mul_dvd_mul_right (h i j hi hj hk) _)
  obtain ⟨v,hv⟩ := dividesPair c
  have hp := Nat.lcm_pos (by omega : 0 < n+2) (by omega : 0 < n+6)
  rw [hv] at hp
  apply Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_mul_pos_left hp)
  rw [← hv]
  apply Nat.lcm_dvd
  · have hd := Nat.dvd_lcm_left (n+2) (n+6)
    rw [hv, ← Nat.dvd_gcd_mul_iff_dvd_mul, Nat.gcd_comm] at hd
    exact Nat.dvd_trans hd (Nat.mul_dvd_mul_right (row 2 (Or.inl rfl)) _)
  · have hd := Nat.dvd_lcm_right (n+2) (n+6)
    rw [hv, ← Nat.dvd_gcd_mul_iff_dvd_mul, Nat.gcd_comm] at hd
    exact Nat.dvd_trans hd (Nat.mul_dvd_mul_right (row 6 (Or.inr rfl)) _)

def Linked (n m d : Nat) : Prop :=
  ∃ i j : Nat, (i=2 ∨ i=6) ∧ 1 ≤ j ∧ j ≤ 7 ∧ d ∣ cell n m i j

theorem cellCap {n m d : Nat} (c : Five n m) (a : Linked n m d) :
    (d:Int)^2 ≤ 3000*X n := by
  obtain ⟨i,j,hi,hj,hk,hd⟩ := a
  unfold cell at hd
  have h1 := Nat.dvd_trans (Nat.dvd_trans hd (Nat.gcd_dvd_left ..)) (Nat.gcd_dvd_right ..)
  have h2 := Nat.dvd_trans hd (Nat.gcd_dvd_right ..)
  obtain ⟨hf,hx,hy,hu⟩ := collisionData c
  apply link hx hy hu hf (by omega : (4:Int)-i=2 ∨ (4:Int)-i= -2)
    (by omega : -3 ≤ (4:Int)-j ∧ (4:Int)-j ≤ 3)
  · rw [show X n-(4-i)=((n+i:Nat):Int) by unfold X; omega]
    exact Int.ofNat_dvd.mpr h1
  · rw [show X m-(4-j)=((m+j:Nat):Int) by unfold X; omega]
    exact Int.ofNat_dvd.mpr h2

theorem noTwoCells {n m a b : Nat} (c : Five n m) (ha : Linked n m a) (hb : Linked n m b) :
    a*b < denominator n m := by
  have h := wide c
  have u := cellCap c ha
  have v := cellCap c hb
  apply Int.ofNat_lt.mp
  rw [Int.natCast_mul]
  have hp := Int.pow_nonneg_of_even (m:=(a:Int)-b) (n:=2) (by decide)
  rw [show ((a:Int)-b)^2=(a:Int)^2+(b:Int)^2-2*((a:Int)*b) by grind] at hp
  omega

theorem chainCell {n m d : Nat} (c : Five n m) (hd : d ∣ denominator n m)
    (h : Chain d) : Linked n m d := by
  have ha := concentrate h (by omega) (by omega) (Nat.dvd_trans hd (dividesPair c))
  obtain ⟨j,hj,hk,hb⟩ := somewhere h 6 (Nat.dvd_trans hd (later c))
  rcases ha with ha|ha
  · exact ⟨2,j,Or.inl rfl,hj,hk,Nat.dvd_gcd (Nat.dvd_gcd hd ha) hb⟩
  · exact ⟨6,j,Or.inr rfl,hj,hk,Nat.dvd_gcd (Nat.dvd_gcd hd ha) hb⟩

theorem twoChains {a b : Nat} (ha : Chain a) (hb : Chain b) : hit (a*b) = false := by
  cases e : hit (a*b) with
  | false => rfl
  | true =>
    obtain ⟨n,m,c,hq⟩ := (hit_iff _).mp e
    have h := noTwoCells c (chainCell c (by rw [hq]; exact Nat.dvd_mul_right ..) ha)
      (chainCell c (by rw [hq]; exact Nat.dvd_mul_left ..) hb)
    omega

theorem twoPowers (p r k l : Nat) (hp : 1 < p) (hr : 1 < r)
    (ep : ∀ d : Nat, d ∣ p → d=1 ∨ d=p) (er : ∀ d : Nat, d ∣ r → d=1 ∨ d=r) :
    hit (p^k*r^l) = false :=
  twoChains (powerChain p k hp ep) (powerChain r l hr er)

def Uncovered (q : Nat) := ∀ a b : Nat, Chain a → Chain b → q ≠ a*b

theorem gridRemaining :
    (∀ n m, n+7 ≤ m → D (m%60) 7 = 5*D (n%60) 7 → M m 7 ≠ M n 7) ↔
      ∀ q, Uncovered q → hit q = false := by
  rw [ratio_five_iff]
  constructor
  · exact fun h q _ => h q
  · intro h q
    cases e : hit q with
    | false => rfl
    | true =>
      have hu : Uncovered q := by
        rintro a b ha hb rfl
        rw [twoChains ha hb] at e
        contradiction
      rw [h q hu] at e
      contradiction

#print axioms grid
#print axioms cellCap
#print axioms noTwoCells
#print axioms chainCell
#print axioms twoChains
#print axioms twoPowers
#print axioms gridRemaining
end Seven.Gap
