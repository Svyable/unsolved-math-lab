import FiveCofactor
namespace Seven.Gap.All
set_option maxHeartbeats 8000000

private theorem slopes {i : Int} (h : -3 ≤ i ∧ i ≤ 3) :
    slope i = -120 ∨ slope i = -36 ∨ slope i = 48 ∨ slope i = 720 := by
  have : i= -3 ∨ i= -2 ∨ i= -1 ∨ i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

/-- The tangent estimate at every one of the 49 pairs of positions. -/
theorem cellBound {x y d i j : Int} (hx : 1200 ≤ x) (hy : x < y)
    (hf : F y = 5*F x) (hi : -3 ≤ i ∧ i ≤ 3) (hj : -3 ≤ j ∧ j ≤ 3)
    (ha : d ∣ x-i) (hb : d ∣ y-j) : d^2 ≤ 5000*x := by
  have hu := (Mirror.cone hx hy hf).2
  have ht := tangent hi ha
  have ht' := tangent hj hb
  rw [hf] at ht'
  have t : d^2 ∣ 5*(F x - slope i*(x-i)) := Int.dvd_mul_of_dvd_right ht
  have u := Int.dvd_sub t ht'
  have v := Int.dvd_sub ht' t
  rcases slopes hi with a|a|a|a <;> rcases slopes hj with b|b|b|b <;>
    rw [a,b] at u v <;>
    first | exact Int.le_trans (Int.le_of_dvd (by omega) u) (by omega)
          | exact Int.le_trans (Int.le_of_dvd (by omega) v) (by omega)

theorem chainBound {n m d : Nat} (c : Five n m) (hd : d ∣ M n 7) (t : Chain d) :
    d^2 ≤ 5000*(n+4) := by
  obtain ⟨i,hi,hi',a⟩ := somewhere t 6 hd
  obtain ⟨j,hj,hj',b⟩ := somewhere t 6 (show d ∣ M m 7 by rw [c.collision]; exact hd)
  obtain ⟨hf,hx,hy,_⟩ := collisionData c
  have h := cellBound (d:=(d:Int)) hx hy hf (by omega : -3 ≤ (4:Int)-i ∧ (4:Int)-i ≤ 3)
    (by omega : -3 ≤ (4:Int)-j ∧ (4:Int)-j ≤ 3)
    (by rw [show X n-(4-i)=((n+i:Nat):Int) by unfold X; omega]; exact Int.ofNat_dvd.mpr a)
    (by rw [show X m-(4-j)=((m+j:Nat):Int) by unfold X; omega]; exact Int.ofNat_dvd.mpr b)
  rw [← Int.natCast_pow] at h
  unfold X at h
  omega

def tailPart (a : Nat) := a / Nat.gcd a 3600

theorem tailDvd (a : Nat) : tailPart a ∣ a := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)

private theorem cube {d a : Nat} (h : d ∣ tailPart a) (u : d ∣ 60) : d^3 ∣ a := by
  have t : d ∣ Nat.gcd a 3600 := Nat.dvd_gcd (Nat.dvd_trans h (tailDvd a))
    (Nat.dvd_trans u (by decide))
  have e : Nat.gcd a 3600 * tailPart a = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have h2 : d*d ∣ a := by
    have k := Nat.mul_dvd_mul t h
    rwa [e] at k
  have t2 : d*d ∣ Nat.gcd a 3600 := Nat.dvd_gcd h2 (Nat.mul_dvd_mul u u)
  have k := Nat.mul_dvd_mul t2 h
  rw [e] at k
  rwa [show d^3=d*d*d by grind]

theorem apart {a b : Nat} (hab : a < b) (h : b ≤ a+6) :
    Nat.gcd (tailPart a) (tailPart b) = 1 := by
  let d := Nat.gcd (tailPart a) (tailPart b)
  have u : d ∣ tailPart a := Nat.gcd_dvd_left ..
  have v : d ∣ tailPart b := Nat.gcd_dvd_right ..
  have f := Nat.dvd_sub (Nat.dvd_trans v (tailDvd b)) (Nat.dvd_trans u (tailDvd a))
  have k : b-a=1 ∨ b-a=2 ∨ b-a=3 ∨ b-a=4 ∨ b-a=5 ∨ b-a=6 := by omega
  have w : d ∣ 60 := Nat.dvd_trans f (by rcases k with k|k|k|k|k|k <;> rw [k] <;> decide)
  have z := Nat.le_of_dvd (by omega : 0 < b-a) (Nat.dvd_sub (cube v w) (cube u w))
  have pos : d ≠ 0 := by intro e; rw [e,Nat.zero_dvd] at w; omega
  change d = 1
  by_cases e : d ≥ 2
  · have := Nat.pow_le_pow_left e 3
    omega
  omega

theorem forcedSplit {n m z i : Nat} (c : Five n m) (hz : z=n ∨ z=m)
    (hi : 1 ≤ i) (hi' : i ≤ 7) : ¬ Chain (tailPart (z+i)) := by
  intro h
  obtain ⟨hf,hx,hy,_⟩ := collisionData c
  have ht := farther hx hy hf
  have a := (universal z 7 _).mp (Nat.dvd_refl (M z 7)) i hi hi'
  have e : M z 7 = M n 7 := by rcases hz with rfl|rfl; rfl; exact c.collision
  rw [e] at a
  have u := chainBound c (Nat.dvd_trans (tailDvd _) a) h
  have v := Nat.le_of_dvd (by decide : 0 < 3600) (Nat.gcd_dvd_right (z+i) 3600)
  have j := Nat.mul_le_mul_right (tailPart (z+i)) v
  rw [show Nat.gcd (z+i) 3600 * tailPart (z+i) = z+i from
    Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)] at j
  unfold X at ht hy
  have b := Nat.pow_le_pow_left (by omega : n+4 ≤ 7200*tailPart (z+i)) 2
  rw [Nat.mul_pow] at b
  have w := Nat.mul_le_mul_right (n+4) (by omega : 10^14 ≤ n+4)
  rw [← Nat.pow_two] at w
  omega

def IsPrime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d=1 ∨ d=p

private theorem primeFactor (x : Nat) (hx : 1 < x) : ∃ p, IsPrime p ∧ p ∣ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : IsPrime x
    · exact ⟨x,h,Nat.dvd_refl _⟩
    apply Classical.byContradiction
    intro hn
    apply h
    refine ⟨hx,?_⟩
    intro d hd
    have := Nat.le_of_dvd (by omega : 0 < x) hd
    by_cases e : d≤1
    · have z : d ≠ 0 := by intro t; rw [t,Nat.zero_dvd] at hd; omega
      exact Or.inl (by omega)
    by_cases t : d=x
    · exact Or.inr t
    obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
    exact False.elim (hn ⟨p,hp,Nat.dvd_trans hpd hd⟩)

private theorem two {x : Nat} (hx : 0<x) (h : ¬ Chain x) :
    ∃ p q, IsPrime p ∧ IsPrime q ∧ p ∣ x ∧ q ∣ x ∧ p ≠ q := by
  apply Classical.byContradiction
  intro hn
  apply h
  intro a b ha hb
  have pos {d : Nat} (hd : d ∣ x) : 0<d := by
    apply Nat.pos_of_ne_zero
    intro z
    rw [z,Nat.zero_dvd] at hd
    omega
  have large {j k : Nat} (hj : 0 < j) (t : ¬ j ∣ k) : 1 < j / Nat.gcd j k := by
    have u := Nat.div_pos (Nat.gcd_le_left k hj) (Nat.gcd_pos_of_pos_left k hj)
    by_cases e : j / Nat.gcd j k = 1
    · have v := Nat.div_mul_cancel (Nat.gcd_dvd_left j k)
      rw [e,Nat.one_mul] at v
      exact False.elim (t (Nat.gcd_eq_left_iff_dvd.mp v))
    omega
  by_cases e : a ∣ b
  · exact Or.inl e
  by_cases f : b ∣ a
  · exact Or.inr f
  obtain ⟨p,hp,u⟩ := primeFactor _ (large (pos ha) e)
  obtain ⟨q,hq,v⟩ := primeFactor _ (large (pos hb) f)
  refine False.elim (hn ⟨p,q,hp,hq,Nat.dvd_trans u (Nat.dvd_trans
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)) ha),Nat.dvd_trans v
      (Nat.dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)) hb),?_⟩)
  intro t
  rw [← t,Nat.gcd_comm b a] at v
  have w := Nat.dvd_gcd u v
  rw [Nat.gcd_div_gcd_div_gcd_of_pos_left (pos ha)] at w
  have := Nat.le_of_dvd (by decide : 0 < 1) w
  have := hp.1
  omega

/-- Two distinct prime witnesses per position, with all fourteen distinct.
Both orientations give witnesses in the same LCM. -/
theorem fourteen {n m z : Nat} (c : Five n m) (hz : z=n ∨ z=m) :
    ∃ f : Fin 7 × Bool → Nat, (∀ i j, f i = f j → i=j) ∧
      ∀ i, IsPrime (f i) ∧ f i ∣ tailPart (z+(i.1.val+1)) ∧ f i ∣ M n 7 := by
  have h (i : Fin 7) : ∃ r : Bool → Nat, r false ≠ r true ∧
      ∀ b, IsPrime (r b) ∧ r b ∣ tailPart (z+(i.val+1)) := by
    have hp := Nat.div_pos (Nat.gcd_le_left 3600 (by omega : 0 < z+(i.val+1)))
      (Nat.gcd_pos_of_pos_left _ (by omega))
    obtain ⟨p,q,a,b,u,v,t⟩ := two hp (forcedSplit c hz (by omega) (by omega))
    refine ⟨fun w => if w then q else p,t,?_⟩
    intro w
    cases w
    · exact ⟨a,u⟩
    · exact ⟨b,v⟩
  let r := fun i => Classical.choose (h i)
  have s (i) := Classical.choose_spec (h i)
  refine ⟨fun i => r i.1 i.2,?_,?_⟩
  · rintro ⟨i,b⟩ ⟨j,d⟩ e
    change r i b = r j d at e
    obtain ⟨p,u⟩ := (s i).2 b
    have v : r i b ∣ tailPart (z+(j.val+1)) := e.symm ▸ ((s j).2 d).2
    have w := Nat.dvd_gcd u v
    by_cases t : i=j
    · subst j
      have ne : r i false ≠ r i true := (s i).1
      cases b <;> cases d <;> simp_all
    have k : Nat.gcd (tailPart (z+(i.val+1))) (tailPart (z+(j.val+1)))=1 := by
      by_cases l : i.val < j.val
      · exact apart (by omega) (by omega)
      rw [Nat.gcd_comm]
      exact apart (by omega) (by omega)
    rw [k] at w
    have := Nat.le_of_dvd (by decide : 0 < 1) w
    have hp := p.1
    omega
  · rintro ⟨i,b⟩
    obtain ⟨p,u⟩ := (s i).2 b
    have e : M z 7 = M n 7 := by rcases hz with rfl|rfl; rfl; exact c.collision
    rw [← e]
    exact ⟨p,u,Nat.dvd_trans u (Nat.dvd_trans (tailDvd _)
      ((universal z 7 _).mp (Nat.dvd_refl _) _ (by omega) (by omega)))⟩

#print axioms cellBound
#print axioms chainBound
#print axioms apart
#print axioms forcedSplit
#print axioms fourteen
end Seven.Gap.All
