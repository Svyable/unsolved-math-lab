import FiveMirrorTest
namespace Seven.Gap.Mirror
set_option maxHeartbeats 6000000

private theorem fiveFree {a : Nat} (h : ¬ 5 ∣ a) : Nat.gcd 5 a = 1 := by
  have t := Nat.gcd_dvd_left 5 a
  have u := Nat.gcd_dvd_right 5 a
  have e := Nat.le_of_dvd (by decide : 0 < 5) t
  generalize Nat.gcd 5 a = k at *
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all

private theorem cancelFive {a b : Nat} (h : ¬ 5 ∣ a) (t : 5 ∣ a*b) : 5 ∣ b := by
  have := Nat.dvd_gcd_mul_iff_dvd_mul.mpr t
  rwa [fiveFree h,Nat.one_mul] at this

private theorem residue (n : Nat) : ¬ 25 ∣ D (n%60) 7 ∧
    (5 ∣ D (n%60) 7 ↔ n%5=3 ∨ n%5=4) := by
  have t : ∀ i : Fin 60, ¬ 25 ∣ D i.val 7 ∧
      (5 ∣ D i.val 7 ↔ i.val%5=3 ∨ i.val%5=4) := by decide
  have u := t ⟨n%60,by omega⟩
  change ¬ 25 ∣ D (n%60) 7 ∧ (5 ∣ D (n%60) 7 ↔ n%60%5=3 ∨ n%60%5=4) at u
  rwa [show n%60%5=n%5 by omega] at u

private theorem factor {n m : Nat} (c : Five n m) :
    scale (denominator n m)*denominator n m = (n+2)*(n+6) ∧
    scale (denominator n m)*numerator (denominator n m) = (m+2)*(m+6) := by
  obtain ⟨a,b⟩ := factorZ c
  unfold Z X at a b
  constructor <;> apply Int.ofNat_inj.mp <;>
    simp only [Int.natCast_mul,Int.natCast_add] <;> grind

theorem fiveDivides {n m : Nat} (c : Five n m) : 5 ∣ numerator (denominator n m) := by
  have hn : ¬ 5 ∣ D (n%60) 7 := by
    intro h
    apply (residue m).1
    rw [c.ratio]
    exact Nat.mul_dvd_mul (Nat.dvd_refl 5) h
  have hm := (residue m).2.mp (by rw [c.ratio]; exact Nat.dvd_mul_right ..)
  have hn' := mt (residue n).2.mpr hn
  obtain ⟨a,b⟩ := factor c
  apply cancelFive (a:=scale (denominator n m))
  · intro h
    have v := Nat.dvd_trans h (Nat.dvd_mul_right _ (denominator n m))
    rw [a] at v
    have := cancelFive (by omega : ¬ 5 ∣ n+2) v
    omega
  · rw [b]
    rcases hm with l|l
    · exact Nat.dvd_trans (by omega : 5 ∣ m+2) (Nat.dvd_mul_right ..)
    · exact Nat.dvd_trans (by omega : 5 ∣ m+6) (Nat.dvd_mul_left ..)

/-- Product off the two distinguished rows. -/
def core (n : Nat) := (n+1)*(n+3)*(n+4)*(n+5)*(n+7)

private theorem expand (n : Nat) : F (X n) = Z (X n)*(core n:Int) := by
  unfold F Z X core
  simp only [Int.natCast_mul,Int.natCast_add]
  grind

theorem transfer {n m : Nat} (c : Five n m) :
    (numerator (denominator n m)/5)*core m = denominator n m*core n := by
  have h := (collisionData c).1
  obtain ⟨a,b⟩ := factorZ c
  have hp := Nat.mul_div_cancel' (fiveDivides c)
  have hg : 0 < (scale (denominator n m):Int) := by
    simp only [scale,Int.natCast_add,Int.natCast_one]
    omega
  rw [expand,expand,← a,← b,← hp] at h
  rw [Int.natCast_mul] at h
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mul,Int.natCast_mul]
  apply Int.eq_of_mul_eq_mul_left (by omega : 5*(scale (denominator n m):Int) ≠ 0)
  grind

theorem fiveColumns {n m : Nat} (c : Five n m) :
    let q := denominator n m
    let r := numerator q / 5
    Row.FourRequired q ∧ Row.FourRequired r ∧ Nat.gcd q r = 1 ∧
      ∃ t : Nat, core m = q*t ∧ core n = r*t := by
  let q := denominator n m
  let r := numerator q / 5
  have hitq : hit q = true := (hit_iff _).mpr ⟨n,m,c,rfl⟩
  obtain ⟨ha,_,hc⟩ := bothSplit hitq
  have hp : r*5 = numerator q := Nat.div_mul_cancel (fiveDivides c)
  have he : Nat.gcd q r = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hc]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left ..) (Nat.dvd_trans (Nat.gcd_dvd_right ..)
      (by rw [← hp]; exact Nat.dvd_mul_right ..))
  have hr : Row.FourRequired r := by
    intro a b d x y z e
    apply (padded hitq).2 a b d 5 x y z (by decide)
    exact hp.symm.trans (congrArg (fun v => v*5) e)
  have ht : r*core m=q*core n := transfer c
  have hu : q ∣ r*core m := by rw [ht]; exact Nat.dvd_mul_right ..
  have hv := Nat.dvd_gcd_mul_iff_dvd_mul.mpr hu
  rw [he,Nat.one_mul] at hv
  obtain ⟨t,h⟩ := hv
  refine ⟨ha,hr,he,t,h,?_⟩
  rw [h,Nat.mul_left_comm] at ht
  exact Nat.eq_of_mul_eq_mul_left (necessary hitq).1 ht.symm

private theorem periodic (k n : Nat) :
    core n % k = core (n%k) % k ∧
    (n+2)*(n+6)%k = (n%k+2)*(n%k+6)%k := by
  have mul {a b u v : Nat} (e : a%k=u%k) (f : b%k=v%k) :
      a*b%k=u*v%k := by rw [Nat.mul_mod a,Nat.mul_mod u,e,f]
  have t (j : Nat) := (Nat.mod_add_mod n k j).symm
  exact ⟨mul (mul (mul (mul (t 1) (t 3)) (t 4)) (t 5)) (t 7),mul (t 2) (t 6)⟩

private theorem coreFive (n : Nat) : 5 ∣ core n := by
  have t : ∀ i : Fin 5, core i.val % 5 = 0 := by decide
  rw [Nat.dvd_iff_mod_eq_zero,(periodic 5 n).1]
  exact t ⟨_,by omega⟩

theorem sharedFive {n m : Nat} (c : Five n m) :
    ∃ u : Nat, core n = numerator (denominator n m)*u ∧
      core m = 5*denominator n m*u := by
  obtain ⟨_,_,_,t,hm,hn⟩ := fiveColumns c
  have free : ¬ 5 ∣ denominator n m := by
    intro h
    have := Nat.dvd_gcd h (fiveDivides c)
    rw [(dual ((hit_iff _).mpr ⟨n,m,c,rfl⟩)).2.2] at this
    omega
  have h := coreFive m
  rw [hm] at h
  obtain ⟨u,hu⟩ := cancelFive free h
  refine ⟨u,?_,?_⟩
  · rw [hn,hu,← Nat.mul_assoc,Nat.div_mul_cancel (fiveDivides c)]
  · rw [hm,hu]; ac_rfl

theorem squareCase {n m : Nat} (c : Five n m) (h : 25 ∣ numerator (denominator n m)) :
    (n%25=20 ∨ n%25=21 ∨ n%25=22) ∧ (m%25=19 ∨ m%25=23) ∧ ¬ 25 ∣ core m := by
  have hn : ¬ 5 ∣ D (n%60) 7 := by
    intro u
    apply (residue m).1
    rw [c.ratio]
    exact Nat.mul_dvd_mul (Nat.dvd_refl 5) u
  have t : ∀ i : Fin 25,
      (core i.val%25=0 → i.val%5 ≠ 3 → i.val%5 ≠ 4 →
        i.val=20 ∨ i.val=21 ∨ i.val=22) ∧
      ((i.val+2)*(i.val+6)%25=0 → (i.val=19 ∨ i.val=23) ∧ core i.val%25≠0) := by decide
  obtain ⟨u,hu,_⟩ := sharedFive c
  have a : 25 ∣ core n := hu ▸ Nat.dvd_trans h (Nat.dvd_mul_right ..)
  have b : 25 ∣ (m+2)*(m+6) := by
    rw [← (factor c).2]
    exact Nat.dvd_trans h (Nat.dvd_mul_left ..)
  have e := mt (residue n).2.mpr hn
  rw [Nat.dvd_iff_mod_eq_zero,(periodic 25 n).1] at a
  rw [Nat.dvd_iff_mod_eq_zero,(periodic 25 m).2] at b
  rw [Nat.dvd_iff_mod_eq_zero,(periodic 25 m).1]
  exact ⟨(t ⟨n%25,by omega⟩).1 a (by change n%25%5 ≠ 3; omega)
    (by change n%25%5 ≠ 4; omega), (t ⟨m%25,by omega⟩).2 b⟩

private theorem parityOf {a b p q : Nat} (k : Nat) (hk : 0<k)
    (ha : a%(2*k)=k) (hb : b%(2*k)=k)
    (e : a*p=b*q) : p%2=q%2 := by
  have f (x v : Nat) (h : x%(2*k)=k) : x*v%(2*k) = k*(v%2) := by
    rw [Nat.mul_mod x v,h,Nat.mul_mod_mod]
    conv => lhs; rw [Nat.mul_comm k v]
    rw [Nat.mul_mod_mul_right, Nat.mul_comm]
  have t := congrArg (fun z => z%(2*k)) e
  change a*p%(2*k) = b*q%(2*k) at t
  rw [f a p ha,f b q hb] at t
  exact Nat.eq_of_mul_eq_mul_left hk t

theorem odd {n m : Nat} (c : Five n m) :
    denominator n m % 2 = 1 ∧ numerator (denominator n m) % 2 = 1 := by
  have typ (z : Nat) :
      (z%4=0 ↔ ¬ 8 ∣ D (z%60) 7) ∧
      (z%4=0 → (z+2)*(z+6)%8=4) ∧
      (z%4=2 → core z%4=2) ∧
      (z%2≠0 → (z+2)*(z+6)%2=1) := by
    have s : ∀ i : Fin 60, i.val%4=0 ↔ ¬ 8 ∣ D i.val 7 := by decide
    have t : ∀ i : Fin 8, (i.val%4=0 → (i.val+2)*(i.val+6)%8=4) ∧
        (i.val%4=2 → core (i.val%4)%4=2) ∧
        (i.val%2≠0 → (i.val%2+2)*(i.val%2+6)%2=1) := by decide
    have w := s ⟨z%60,by omega⟩
    change z%60%4=0 ↔ ¬ 8 ∣ D (z%60) 7 at w
    rw [show z%60%4=z%4 by omega] at w
    have zt := t ⟨z%8,by omega⟩
    simp only [show z%8%4=z%4 by omega,show z%8%2=z%2 by omega] at zt
    rw [(periodic 8 z).2,(periodic 4 z).1,(periodic 2 z).2]
    exact ⟨w,zt⟩
  obtain ⟨a,b⟩ := factor c
  have e : (n+2)*(n+6)*numerator (denominator n m) = (m+2)*(m+6)*denominator n m := by
    rw [← a,← b]; ac_rfl
  have par := pairParity c
  have four : n%4=0 ↔ m%4=0 := by
    rw [(typ n).1,(typ m).1,c.ratio]
    omega
  have hp : numerator (denominator n m)%2=denominator n m%2 := by
    by_cases u : n%2=0
    · by_cases v : n%4=0
      · exact parityOf 4 (by decide) ((typ n).2.1 v) ((typ m).2.1 (four.mp v)) e
      obtain ⟨t,tn,tm⟩ := sharedFive c
      have j : core m*numerator (denominator n m)=core n*(5*denominator n m) := by
        rw [tm,tn]; ac_rfl
      have h := parityOf 2 (by decide) ((typ m).2.2.1 (by omega)) ((typ n).2.2.1 (by omega)) j
      omega
    exact parityOf 1 (by decide) ((typ n).2.2.2 u) ((typ m).2.2.2 (by omega)) e
  by_cases v : denominator n m%2=0
  · have h := Nat.dvd_gcd (by omega : 2 ∣ denominator n m)
      (by omega : 2 ∣ numerator (denominator n m))
    rw [(dual ((hit_iff _).mpr ⟨n,m,c,rfl⟩)).2.2] at h
    omega
  omega

#print axioms fiveDivides
#print axioms transfer
#print axioms fiveColumns
#print axioms sharedFive
#print axioms squareCase
#print axioms odd
end Seven.Gap.Mirror
