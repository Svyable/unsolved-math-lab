import FiveSplit
namespace Seven.Gap
set_option maxHeartbeats 4000000

def Chain (q : Nat) : Prop :=
  ∀ a b : Nat, a ∣ q → b ∣ q → a ∣ b ∨ b ∣ a

private theorem dropFactor {p a k : Nat} (prime : ∀ d : Nat, d ∣ p → d=1 ∨ d=p)
    (h : a ∣ p^(k+1)) (ha : ¬ p ∣ a) : a=1 := by
  have hg : Nat.gcd a p = 1 := by
    rcases prime _ (Nat.gcd_dvd_right a p) with e|e
    · exact e
    · exact False.elim (ha (e ▸ Nat.gcd_dvd_left a p))
  have h1 := Nat.gcd_pow_right_of_gcd_eq_one (k:=k+1) hg
  rw [Nat.gcd_eq_left_iff_dvd.mpr h] at h1
  exact h1

theorem powerChain (p k : Nat) (hp : 1 < p)
    (prime : ∀ d : Nat, d ∣ p → d=1 ∨ d=p) : Chain (p^k) := by
  induction k with
  | zero =>
    intro a b ha _
    rw [Nat.pow_zero] at ha
    exact Or.inl ((Nat.dvd_one.mp ha).symm ▸ Nat.one_dvd b)
  | succ k ih =>
    intro a b ha hb
    by_cases ea : p ∣ a
    · by_cases eb : p ∣ b
      · obtain ⟨u,rfl⟩ := ea
        obtain ⟨v,rfl⟩ := eb
        rw [Nat.pow_succ'] at ha hb
        have pos : 0 < p := by omega
        rcases ih u v (Nat.dvd_of_mul_dvd_mul_left pos ha)
          (Nat.dvd_of_mul_dvd_mul_left pos hb) with h|h
        · exact Or.inl (Nat.mul_dvd_mul_left _ h)
        · exact Or.inr (Nat.mul_dvd_mul_left _ h)
      · rw [dropFactor prime hb eb]; exact Or.inr (Nat.one_dvd _)
    · rw [dropFactor prime ha ea]; exact Or.inl (Nat.one_dvd _)

theorem concentrate {q a b : Nat} (h : Chain q) (ha : 0 < a) (hb : 0 < b)
    (hd : q ∣ Nat.lcm a b) : q ∣ a ∨ q ∣ b := by
  obtain ⟨w,hw⟩ := hd
  have hw0 : 0 < w := by
    have hh := Nat.lcm_pos ha hb
    rw [hw] at hh
    exact Nat.pos_of_mul_pos_left hh
  have left := Nat.dvd_gcd_mul_iff_dvd_mul.mpr
    (show a ∣ q*w by rw [← hw]; exact Nat.dvd_lcm_left ..)
  have right := Nat.dvd_gcd_mul_iff_dvd_mul.mpr
    (show b ∣ q*w by rw [← hw]; exact Nat.dvd_lcm_right ..)
  have aux (d : Nat) (hd : Nat.gcd a q ∣ d) (he : Nat.gcd b q ∣ d) : q ∣ d := by
    apply Nat.dvd_of_mul_dvd_mul_right hw0
    rw [← hw]
    exact Nat.lcm_dvd (Nat.dvd_trans left (Nat.mul_dvd_mul_right hd _))
      (Nat.dvd_trans right (Nat.mul_dvd_mul_right he _))
  rcases h _ _ (Nat.gcd_dvd_right a q) (Nat.gcd_dvd_right b q) with e|e
  · exact Or.inr (Nat.dvd_trans (aux _ e (Nat.dvd_refl _)) (Nat.gcd_dvd_left ..))
  · exact Or.inl (Nat.dvd_trans (aux _ (Nat.dvd_refl _) e) (Nat.gcd_dvd_left ..))

theorem somewhere {q m : Nat} (h : Chain q) (k : Nat) (hd : q ∣ M m (k+1)) :
    ∃ i : Nat, 1 ≤ i ∧ i ≤ k+1 ∧ q ∣ m+i := by
  have pos (r : Nat) : 0 < M m r := by
    induction r with
    | zero => exact Nat.zero_lt_one
    | succ r ih => exact Nat.lcm_pos ih (by omega)
  induction k with
  | zero => exact ⟨1,by decide,by decide,by simpa [M] using hd⟩
  | succ k ih =>
    rw [M] at hd
    rcases concentrate h (pos (k+1)) (by omega) hd with e|e
    · obtain ⟨i,hi,hk,he⟩ := ih e
      exact ⟨i,hi,by omega,he⟩
    · exact ⟨k+1+1,by omega,by omega,by rwa [← Nat.add_assoc]⟩

theorem split {n m : Nat} (c : Five n m) : ¬ Chain (denominator n m) := by
  intro h
  have hx := concentrate h (by omega) (by omega) (dividesPair c)
  have hs : ∃ i : Int, (i=2 ∨ i= -2) ∧ (denominator n m:Int) ∣ X n-i := by
    rcases hx with a|a
    · exact ⟨2,Or.inl rfl,by rw [show X n-2=((n+2:Nat):Int) by unfold X; omega]; exact Int.ofNat_dvd.mpr a⟩
    · exact ⟨-2,Or.inr rfl,by rw [show X n- -2=((n+6:Nat):Int) by unfold X; omega]; exact Int.ofNat_dvd.mpr a⟩
  have hd : denominator n m ∣ M m 7 := by
    rw [c.collision]
    apply Nat.dvd_trans (dividesPair c)
    have u := (universal n 7 _).mp (Nat.dvd_refl (M n 7))
    exact Nat.lcm_dvd (u 2 (by decide) (by decide)) (u 6 (by decide) (by decide))
  obtain ⟨r,hr,hk,he⟩ := somewhere h 6 hd
  obtain ⟨i,hi,ha⟩ := hs
  apply noSingleLink c i (4-r) hi (by omega) ha
  rw [show X m-(4-r)=((m+r:Nat):Int) by unfold X; omega]
  exact Int.ofNat_dvd.mpr he

theorem primePowerExcluded (p k : Nat) (hp : 1 < p)
    (prime : ∀ d : Nat, d ∣ p → d=1 ∨ d=p) : hit (p^k) = false := by
  cases e : hit (p^k) with
  | false => rfl
  | true =>
    obtain ⟨n,m,c,he⟩ := (hit_iff _).mp e
    exact False.elim (split c (by rw [he]; exact powerChain p k hp prime))

theorem remaining :
    (∀ n m, n+7 ≤ m → D (m%60) 7 = 5*D (n%60) 7 → M m 7 ≠ M n 7) ↔
      ∀ q, ¬ Chain q → hit q = false := by
  rw [ratio_five_iff]
  constructor
  · exact fun h q _ => h q
  · intro h q
    cases e : hit q with
    | false => rfl
    | true =>
      obtain ⟨n,m,c,rfl⟩ := (hit_iff _).mp e
      rw [h _ (split c)] at e
      contradiction

theorem splitControls :
    hit (2^100) = false ∧ hit 1 = false ∧ ¬ Chain 12 ∧ hit 12 = false ∧
    Nat.lcm 3 4 = 12 ∧ ¬ (12 ∣ (3:Nat)) ∧ ¬ (12 ∣ (4:Nat)) ∧
    P 1199 7 < P 1200 7 := by
  have h : ∀ d : Nat, d ∣ 2 → d=1 ∨ d=2 := by
    intro d hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    have : d=0 ∨ d=1 ∨ d=2 := by omega
    rcases this with rfl|rfl|rfl <;> simp_all
  refine ⟨primePowerExcluded 2 100 (by decide) h,
    primePowerExcluded 2 0 (by decide) h, ?_, by decide +kernel⟩
  intro c
  exact (by decide : ¬ ((3:Nat) ∣ 4 ∨ (4:Nat) ∣ 3)) (c 3 4 (by decide) (by decide))

#print axioms powerChain
#print axioms concentrate
#print axioms somewhere
#print axioms split
#print axioms primePowerExcluded
#print axioms remaining
#print axioms splitControls
end Seven.Gap
