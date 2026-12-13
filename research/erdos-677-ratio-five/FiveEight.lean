import FiveMirror
namespace Seven.Gap.Mirror

private theorem sides {n m d : Nat} (c : Five n m)
    (hd : d ∣ numerator (denominator n m)) (h : Chain d) :
    (d:Int) ∣ X m+2 ∨ (d:Int) ∣ X m+ -2 := by
  rcases concentrate h (by omega) (by omega) (Nat.dvd_trans hd (dividesReverse c)) with u|u
  · right
    rw [show X m+ -2=((m+2:Nat):Int) by unfold X; omega]
    exact Int.ofNat_dvd.mpr u
  · left
    rw [show X m+2=((m+6:Nat):Int) by unfold X; omega]
    exact Int.ofNat_dvd.mpr u

private theorem pair {n m a b d : Nat} (c : Five n m) (hd : Chain d)
    (e : numerator (denominator n m)=a*b*d) {i : Int} (hi : i=2 ∨ i= -2)
    (u : (a:Int) ∣ X m+i) (v : (b:Int) ∣ X m+i) : False := by
  have pos : 0 < d := by
    have hp := reverseWide c
    have hx := (collisionData c).2.1
    rw [e] at hp
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.mul_zero,Int.natCast_zero] at hp
    omega
  apply noSmallCover c i hi pos (reverseCap c (by rw [e]; exact Nat.dvd_mul_left ..) hd)
  rw [e,Int.natCast_mul,Int.natCast_mul,show (X m+i)^2=(X m+i)*(X m+i) by grind]
  exact Int.mul_dvd_mul (Int.mul_dvd_mul u v) (Int.dvd_refl _)

theorem numeratorSplit {n m : Nat} (c : Five n m) :
    Row.FourRequired (numerator (denominator n m)) := by
  intro a b d ha hb hd e
  have e2 : numerator (denominator n m)=a*d*b := by rw [e]; ac_rfl
  have e3 : numerator (denominator n m)=b*d*a := by rw [e]; ac_rfl
  have l := sides c (by rw [e3]; exact Nat.dvd_mul_left ..) ha
  have r := sides c (by rw [e2]; exact Nat.dvd_mul_left ..) hb
  have t := sides c (by rw [e]; exact Nat.dvd_mul_left ..) hd
  rcases l with u|u <;> rcases r with v|v <;> rcases t with w|w <;>
    first
    | exact pair c hd e (i:=2) (Or.inl rfl) u v
    | exact pair c hd e (i:= -2) (Or.inr rfl) u v
    | exact pair c hb e2 (i:=2) (Or.inl rfl) u w
    | exact pair c hb e2 (i:= -2) (Or.inr rfl) u w
    | exact pair c ha e3 (i:=2) (Or.inl rfl) v w
    | exact pair c ha e3 (i:= -2) (Or.inr rfl) v w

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
