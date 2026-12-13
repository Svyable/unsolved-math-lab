import FiveRow
import FiveDual

namespace Seven.Gap.Row
private theorem sides {n m d : Nat} (a : Linked n m d) :
    (d:Int) ∣ X n+2 ∨ (d:Int) ∣ X n+ -2 := by
  obtain ⟨i,j,hi,_,_,hd⟩ := a
  unfold cell at hd
  have h := Nat.dvd_trans (Nat.dvd_trans hd (Nat.gcd_dvd_left ..)) (Nat.gcd_dvd_right ..)
  rcases hi with rfl|rfl
  · right
    rw [show X n+ -2=((n+2:Nat):Int) by unfold X; omega]
    exact Int.ofNat_dvd.mpr h
  · left
    rw [show X n+2=((n+6:Nat):Int) by unfold X; omega]
    exact Int.ofNat_dvd.mpr h

private theorem pair {n m a b d : Nat} (c : Five n m) (hd : Linked n m d)
    (e : denominator n m=a*b*d) {i : Int} (hi : i=2 ∨ i= -2)
    (u : (a:Int) ∣ X n+i) (v : (b:Int) ∣ X n+i) : False := by
  have hq := (necessary ((hit_iff _).mpr ⟨n,m,c,rfl⟩)).1
  have pos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [e,z,Nat.mul_zero] at hq
    omega
  apply noRowCover c i hi pos hd
  rw [e,Int.natCast_mul,Int.natCast_mul,show (X n+i)^2=(X n+i)*(X n+i) by grind]
  exact Int.mul_dvd_mul (Int.mul_dvd_mul u v) (Int.dvd_refl _)

theorem noThreeCells {n m a b d : Nat} (c : Five n m) (ha : Linked n m a)
    (hb : Linked n m b) (hd : Linked n m d) (e : denominator n m=a*b*d) : False := by
  have e2 : denominator n m=a*d*b := by rw [e]; ac_rfl
  have e3 : denominator n m=b*d*a := by rw [e]; ac_rfl
  rcases sides ha with u|u <;> rcases sides hb with v|v <;> rcases sides hd with w|w <;>
    first
    | exact pair c hd e (i:=2) (Or.inl rfl) u v
    | exact pair c hd e (i:= -2) (Or.inr rfl) u v
    | exact pair c hb e2 (i:=2) (Or.inl rfl) u w
    | exact pair c hb e2 (i:= -2) (Or.inr rfl) u w
    | exact pair c ha e3 (i:=2) (Or.inl rfl) v w
    | exact pair c ha e3 (i:= -2) (Or.inr rfl) v w

theorem threeChains {a b d : Nat} (ha : Chain a) (hb : Chain b) (hd : Chain d) :
    hit (a*b*d) = false := by
  cases e : hit (a*b*d) with
  | false => rfl
  | true =>
    obtain ⟨n,m,c,hq⟩ := (hit_iff _).mp e
    exact False.elim (noThreeCells c
      (chainCell c (by rw [hq,Nat.mul_assoc]; exact Nat.dvd_mul_right ..) ha)
      (chainCell c (by rw [hq]; exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)) hb)
      (chainCell c (by rw [hq]; exact Nat.dvd_mul_left ..) hd) hq)

theorem threePowers (p r s k l t : Nat) (hp : 1 < p) (hr : 1 < r) (hs : 1 < s)
    (ep : ∀ d : Nat, d ∣ p → d=1 ∨ d=p) (er : ∀ d : Nat, d ∣ r → d=1 ∨ d=r)
    (es : ∀ d : Nat, d ∣ s → d=1 ∨ d=s) : hit (p^k*r^l*s^t) = false :=
  threeChains (powerChain p k hp ep) (powerChain r l hr er) (powerChain s t hs es)

def FourRequired (q : Nat) := ∀ a b d : Nat, Chain a → Chain b → Chain d → q ≠ a*b*d

theorem tripleRemaining :
    (∀ n m, n+7 ≤ m → D (m%60) 7 = 5*D (n%60) 7 → M m 7 ≠ M n 7) ↔
      ∀ q, Survives q → FourRequired q → hit q = false := by
  rw [dualRemaining]
  constructor
  · exact fun h q s _ => h q s
  · intro h q s
    cases e : hit q with
    | false => rfl
    | true =>
      have hu : FourRequired q := by
        rintro a b d ha hb hd rfl
        rw [threeChains ha hb hd] at e
        contradiction
      exact e.symm.trans (h q s hu)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem probe :
    let q : Nat := 18419912968496053762303845494
    let p : Nat := 29173819351277855503491551771
    numerator q = p ∧ scale q=2 ∧ Nat.gcd q p=1 ∧ 0<A q p 7 ∧
    2^2 * A q p 7 ≤1100*(q:Int)^5 ∧ (2:Int) ∣ 900*A q p 2 ∧ q≤10^44*2^11 ∧
    191937036386915^2 < 2*q+4 ∧ 2*q+4 < 191937036386916^2 ∧ hit q=false := by
  decide +kernel

#print axioms noThreeCells
#print axioms threeChains
#print axioms threePowers
#print axioms tripleRemaining
#print axioms probe
/-- In either row, even after paying the full opposite row twice and any
one actual cell, a different column of this row still escapes. -/
theorem rowEscape {n m : Nat} (c : Five n m) (r s j : Nat)
    (hrs : (r=2 ∧ s=6) ∨ (r=6 ∧ s=2)) (hj : 1 ≤ j) (hj' : j ≤ 7) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ 7 ∧ k ≠ j ∧
      ¬ cell n m r k ∣ (n+s)^2 * cell n m r j := by
  let d := cell n m r j
  have hd : Linked n m d := ⟨r,j,by omega,hj,hj',Nat.dvd_refl _⟩
  have hp : 0 < d := by
    have u : d ∣ m+j := Nat.gcd_dvd_right ..
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.zero_dvd] at u
    omega
  apply Classical.byContradiction
  intro hn
  have hq : denominator n m ∣ (n+s)^2*d := by
    apply (grid c _).mpr
    intro i k hi hk hk'
    by_cases e : i=s
    · subst i
      have h := Nat.dvd_trans (Nat.gcd_dvd_left (Nat.gcd (denominator n m) (n+s)) (m+k))
        (Nat.gcd_dvd_right ..)
      rw [show (n+s)^2=(n+s)*(n+s) by grind]
      exact Nat.dvd_trans h (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..))
    have f : i=r := by omega
    subst i
    by_cases he : k=j
    · subst k; exact Nat.dvd_mul_left ..
    exact Classical.byContradiction fun h => hn ⟨k,hk,hk',he,h⟩
  apply noRowCover c ((s:Int)-4) (by omega) hp hd
  rw [show X n+((s:Int)-4)=((n+s:Nat):Int) by unfold X; omega]
  have h := Int.ofNat_dvd.mpr hq
  rw [Int.natCast_mul,Int.natCast_pow] at h
  exact h

#print axioms rowEscape

set_option maxHeartbeats 4000000 in
/-- A 2+2 distribution on actual disjoint intervals survives the forward
grid and the correction ratio. The reverse divisibility already fails. -/
theorem splitControl :
    let n : Nat := 1296
    let m : Nat := 1704
    let q := denominator n m
    let cols : List Nat := [1,2,3,4,5,6,7]
    let rows := [2,6].map (fun i => cols.map (cell n m i))
    n+7 ≤ m ∧ D (m%60) 7 = 5*D (n%60) 7 ∧
    common n m = 12 ∧ q = 11*59*31*7 ∧
    rows = [[11,1,1,1,1,1,59],[31,1,1,7,1,1,1]] ∧
    rows.flatten.foldl Nat.lcm 1 = q ∧ q ∣ M m 7 ∧
    rows.flatten.all (fun d => decide (d^2 ≤ 3000*(n+4) ∧
      ¬ q ∣ (n+2)^2*d ∧ ¬ q ∣ (n+6)^2*d)) = true ∧
    ((m+4)^2-4)/12 = 3*5*19*853 ∧ ¬ (3*5*19*853) ∣ M n 7 ∧
    M m 7 ≠ M n 7 := by
  decide +kernel

#print axioms splitControl
end Seven.Gap.Row
