import FiveEight

namespace Seven.Gap.Mirror

/-- Least positive completion of the square of one row, for positive Q. -/
def rest (Q a : Nat) := Q / Nat.gcd Q (a^2)

theorem completes {Q a d : Nat} (hq : 0 < Q) :
    rest Q a ∣ d ↔ Q ∣ a^2*d := by
  rw [← Nat.dvd_gcd_mul_iff_dvd_mul]
  have e : Nat.gcd Q (a^2)*rest Q a=Q := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  constructor
  · intro h
    have t := Nat.mul_dvd_mul_left (Nat.gcd Q (a^2)) h
    rw [e] at t
    exact t
  · intro h
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.gcd_pos_of_pos_left (a^2) hq)
    rw [e]
    exact h

theorem disjoint {Q a b : Nat} (hq : 0 < Q) (h : Q ∣ Nat.lcm a b) :
    Nat.gcd (rest Q a) (rest Q b) = 1 := by
  let d := Nat.gcd (rest Q a) (rest Q b)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _
    (Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq))
  obtain ⟨w,hw⟩ := h
  have f (x : Nat) (hx : d ∣ rest Q x) (ht : x ∣ Q*w) : x ∣ (Q/d)*w := by
    obtain ⟨k,hk⟩ := hx
    have e : d*(Nat.gcd Q (x^2)*k)=Q := by
      rw [Nat.mul_left_comm,← hk]
      exact Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    have u : Q/d=Nat.gcd Q (x^2)*k := by
      conv => lhs; lhs; rw [← e]
      exact Nat.mul_div_cancel_left _ hd
    rw [u]
    have t : Nat.gcd x Q ∣ Nat.gcd Q (x^2) :=
      Nat.dvd_gcd (Nat.gcd_dvd_right ..) (Nat.dvd_trans (Nat.gcd_dvd_left ..)
        (by rw [Nat.pow_two]; exact Nat.dvd_mul_right ..))
    exact Nat.dvd_trans (Nat.dvd_gcd_mul_iff_dvd_mul.mpr ht)
      (Nat.mul_dvd_mul_right (Nat.dvd_trans t (Nat.dvd_mul_right ..)) _)
  have ha := f a (Nat.gcd_dvd_left ..) (hw ▸ Nat.dvd_lcm_left a b)
  have hb := f b (Nat.gcd_dvd_right ..) (hw ▸ Nat.dvd_lcm_right a b)
  have v := Nat.lcm_dvd ha hb
  rw [hw] at v
  by_cases z : a=0 ∨ b=0
  · rcases z with rfl|rfl <;> simp [rest,Nat.div_self hq]
  have wp : 0 < w := Nat.pos_of_mul_pos_left (hw ▸ Nat.lcm_pos (by omega) (by omega))
  have j := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hq
    (Nat.dvd_trans (Nat.gcd_dvd_left (rest Q a) (rest Q b))
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)))) hd) (Nat.dvd_of_mul_dvd_mul_right wp v)
  change Q ≤ Q/d at j
  change d = 1
  by_cases hd' : 1 < d
  · have := Nat.div_lt_self hq hd'
    omega
  omega

def passes (Q z x : Nat) : Bool :=
  decide (Nat.gcd (rest Q (z+2)) (rest Q (z+6)) = 1 ∧
    576000*(x+4) < (rest Q (z+2))^2 ∧ 576000*(x+4) < (rest Q (z+6))^2)

private theorem passes_of_bound {Q z x : Nat} (hq : 0 < Q)
    (h : Q ∣ Nat.lcm (z+2) (z+6))
    (f : ∀ (d : Nat) (i : Int), i=2 ∨ i= -2 → 0 < d → (d:Int)^2 ≤ 576000*X x →
      (Q:Int) ∣ (X z+i)^2*d → False) : passes Q z x = true := by
  have t (a : Nat) (i : Int) (hi : i=2 ∨ i= -2) (e : X z+i=(a:Int)) :
      576000*(x+4) < (rest Q a)^2 := by
    apply Classical.byContradiction
    intro hn
    apply f (rest Q a) i hi (Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq))
    · rw [← Int.natCast_pow]
      unfold X
      omega
    · have hd := Int.ofNat_dvd.mpr ((completes (a:=a) hq).mp (Nat.dvd_refl _))
      rw [Int.natCast_mul,Int.natCast_pow] at hd
      rw [e]
      exact hd
  exact decide_eq_true ⟨disjoint hq h,t _ (-2) (Or.inr rfl) (by unfold X; omega),
    t _ 2 (Or.inl rfl) (by unfold X; omega)⟩

theorem bothPass {q : Nat} (h : hit q = true) :
    passes q (decode q).1 (decode q).1 = true ∧
    passes (numerator q) (decode q).2 (decode q).1 = true := by
  obtain ⟨n,m,c,rfl⟩ := (hit_iff _).mp h
  rw [(reconstruction c).1]
  have hp := reverseWide c
  have hx := (collisionData c).2.1
  exact ⟨passes_of_bound (necessary h).1 (dividesPair c) (fun _ => Row.noSmallCover c),
    passes_of_bound (by omega) (dividesReverse c) (fun _ => noSmallCover c)⟩

def candidates (q : Nat) : Prop :=
  Excludes q ∧ Excludes (numerator q) ∧ Nat.gcd q (numerator q) = 1 ∧
    passes q (decode q).1 (decode q).1 = true ∧
    passes (numerator q) (decode q).2 (decode q).1 = true

theorem remaining :
    (∀ n m, n+7 ≤ m → D (m%60) 7 = 5*D (n%60) 7 → M m 7 ≠ M n 7) ↔
      ∀ q, candidates q → hit q = false := by
  rw [ratio_five_iff]
  constructor
  · exact fun h q _ => h q
  · intro h q
    cases e : hit q with
    | false => rfl
    | true =>
      obtain ⟨a,b⟩ := padded e
      have c := (bothSplit e).2.2
      exact e.symm.trans (h q ⟨a,b,c,bothPass e⟩)

#print axioms completes
#print axioms disjoint
#print axioms bothPass
#print axioms remaining
end Seven.Gap.Mirror
