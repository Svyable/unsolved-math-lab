import FiveMirror
namespace Seven.Gap.Mirror

private theorem sides {z Q d : Nat} (hl : Q ∣ Nat.lcm (z+2) (z+6))
    (hd : d ∣ Q) (h : Chain d) : (d:Int) ∣ X z+2 ∨ (d:Int) ∣ X z+ -2 := by
  rcases concentrate h (by omega) (by omega) (Nat.dvd_trans hd hl) with u|u
  · right
    rw [show X z+ -2=((z+2:Nat):Int) by unfold X; omega]
    exact Int.ofNat_dvd.mpr u
  · left
    rw [show X z+2=((z+6:Nat):Int) by unfold X; omega]
    exact Int.ofNat_dvd.mpr u

private theorem last {a b d w Q : Nat} (e : Q=a*b*d*w) : d ∣ Q := by
  rw [e]
  exact Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)

private theorem pair {x z Q a b d w : Nat} (hq : 0<Q)
    (hc : ∀ d, d ∣ Q → Chain d → (d:Int)^2 ≤ 4000*X x)
    (hf : ∀ (d : Nat) (i : Int), i=2 ∨ i= -2 → 0 < d → (d:Int)^2 ≤ 576000*X x →
      (Q:Int) ∣ (X z+i)^2*d → False) (hw : w ≤ 12) (hd : Chain d)
    (e : Q=a*b*d*w) {i : Int} (hi : i=2 ∨ i= -2)
    (u : (a:Int) ∣ X z+i) (v : (b:Int) ∣ X z+i) : False := by
  have pos : 0 < d*w := by
    rw [e,Nat.mul_assoc] at hq
    exact Nat.pos_of_mul_pos_left hq
  apply hf (d*w) i hi pos
  · have t := Int.mul_le_mul_of_nonneg_left (monoPow (by omega : 0 ≤ (w:Int))
      (by omega : (w:Int) ≤ 12) 2) (Int.pow_nonneg (by omega : 0 ≤ (d:Int)) : 0 ≤ (d:Int)^2)
    have := hc d (last e) hd
    rw [Int.natCast_mul,Int.mul_pow]
    omega
  · rw [e,Nat.mul_assoc,Int.natCast_mul,Int.natCast_mul,show (X z+i)^2=(X z+i)*(X z+i) by grind]
    exact Int.mul_dvd_mul (Int.mul_dvd_mul u v) (Int.dvd_refl _)

def Excludes (Q : Nat) := ∀ a b d w : Nat, Chain a → Chain b → Chain d → w ≤ 12 → Q ≠ a*b*d*w

private theorem splitSide {x z Q : Nat} (hq : 0<Q) (hl : Q ∣ Nat.lcm (z+2) (z+6))
    (hc : ∀ d, d ∣ Q → Chain d → (d:Int)^2 ≤ 4000*X x)
    (hf : ∀ (d : Nat) (i : Int), i=2 ∨ i= -2 → 0 < d → (d:Int)^2 ≤ 576000*X x →
      (Q:Int) ∣ (X z+i)^2*d → False) : Excludes Q := by
  intro a b d w ha hb hd hw e
  have e2 : Q=a*d*b*w := by rw [e]; ac_rfl
  have e3 : Q=b*d*a*w := by rw [e]; ac_rfl
  have l := sides hl (last e3) ha
  have r := sides hl (last e2) hb
  have t := sides hl (last e) hd
  rcases l with u|u <;> rcases r with v|v <;> rcases t with w|w <;>
    first
    | exact pair hq hc hf hw hd e (i:=2) (Or.inl rfl) u v
    | exact pair hq hc hf hw hd e (i:= -2) (Or.inr rfl) u v
    | exact pair hq hc hf hw hb e2 (i:=2) (Or.inl rfl) u w
    | exact pair hq hc hf hw hb e2 (i:= -2) (Or.inr rfl) u w
    | exact pair hq hc hf hw ha e3 (i:=2) (Or.inl rfl) v w
    | exact pair hq hc hf hw ha e3 (i:= -2) (Or.inr rfl) v w

theorem padded {q : Nat} (h : hit q = true) : Excludes q ∧ Excludes (numerator q) := by
  obtain ⟨n,m,c,rfl⟩ := (hit_iff _).mp h
  have hx := (collisionData c).2.1
  have hp := reverseWide c
  constructor
  · apply splitSide (x:=n) (necessary h).1 (dividesPair c) _ (fun _ => Row.noSmallCover c)
    intro d hd ha
    have := cellCap c (chainCell c hd ha)
    omega
  · exact splitSide (x:=n) (by omega) (dividesReverse c) (fun _ => reverseCap c)
      (fun _ => noSmallCover c)

theorem numeratorSplit {n m : Nat} (c : Five n m) :
    Row.FourRequired (numerator (denominator n m)) := by
  intro a b d ha hb hd
  simpa using (padded ((hit_iff _).mpr ⟨n,m,c,rfl⟩)).2 a b d 1 ha hb hd (by decide)

#print axioms padded
theorem bothSplit {q : Nat} (h : hit q = true) :
    Row.FourRequired q ∧ Row.FourRequired (numerator q) ∧ Nat.gcd q (numerator q) = 1 := by
  obtain ⟨n,m,c,rfl⟩ := (hit_iff _).mp h
  refine ⟨?_,numeratorSplit c,(dual h).2.2⟩
  intro a b d ha hb hd e
  rw [e,Row.threeChains ha hb hd] at h
  contradiction

theorem threePowers {q : Nat} (h : hit q = true) (p r s k l t : Nat)
    (hp : 1 < p) (hr : 1 < r) (hs : 1 < s)
    (ep : ∀ d : Nat, d ∣ p → d=1 ∨ d=p) (er : ∀ d : Nat, d ∣ r → d=1 ∨ d=r)
    (es : ∀ d : Nat, d ∣ s → d=1 ∨ d=s) :
    q ≠ p^k*r^l*s^t ∧ numerator q ≠ p^k*r^l*s^t := by
  obtain ⟨a,b,_⟩ := bothSplit h
  exact ⟨a _ _ _ (powerChain p k hp ep) (powerChain r l hr er) (powerChain s t hs es),
    b _ _ _ (powerChain p k hp ep) (powerChain r l hr er) (powerChain s t hs es)⟩

#print axioms numeratorSplit
#print axioms bothSplit
#print axioms threePowers
end Seven.Gap.Mirror
