import Init

/-! Erdős 1148. A restricted variant in the square block n = k² + r,
0 ≤ r ≤ 2k. All arithmetic is in ℕ. No prime distribution input. -/
namespace SquareBoundary
set_option maxHeartbeats 1000000

/-- The usual positive divisor definition, kept independent of Mathlib. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def Thin (j t : Nat) : Prop := ∃ a p, 0 < a ∧ a ≤ j ∧ Prime p ∧ t = a*p

/-- A product with both factors strictly above j. -/
def Wide (j t : Nat) : Prop := ∃ a b, j < a ∧ a ≤ b ∧ t = a*b

private theorem divides_product {p a b : Nat} (hp : Prime p) (h : p ∣ a*b) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with hg | hg
  · have hd := Nat.dvd_gcd (Nat.dvd_mul_right p b) h
    rw [Nat.gcd_mul_right, hg, Nat.one_mul] at hd
    exact Or.inr hd
  · have hd := Nat.gcd_dvd_right p a
    rw [hg] at hd
    exact Or.inl hd

theorem incompatible {j t : Nat} (h : Thin j t) : ¬ Wide j t := by
  obtain ⟨c,p,_,hc,hp,ht⟩ := h
  rintro ⟨a,b,ha,hab,he⟩
  have hd : p ∣ a*b := he ▸ (ht.symm ▸ Nat.dvd_mul_left p c : p ∣ t)
  rcases divides_product hp hd with h | h
  · have hpa := Nat.le_of_dvd (by omega : 0 < a) h
    have h1 := Nat.mul_lt_mul_of_pos_right (show c < b by omega) (show 0 < p by have := hp.1; omega)
    have h2 := Nat.mul_le_mul_left b hpa
    rw [Nat.mul_comm b a] at h2
    omega
  · have hpb := Nat.le_of_dvd (by omega : 0 < b) h
    have h1 := Nat.mul_lt_mul_of_pos_right (show c < a by omega) (show 0 < p by have := hp.1; omega)
    have h2 := Nat.mul_le_mul_left a hpb
    omega

private theorem maximum {P : Nat → Prop} {n : Nat} (h : ∃ i, i ≤ n ∧ P i) :
    ∃ i, i ≤ n ∧ P i ∧ ∀ l, l ≤ n → P l → l ≤ i := by
  induction n with
  | zero =>
    obtain ⟨i,hi,hp⟩ := h
    exact ⟨i,hi,hp,fun l hl _ => by omega⟩
  | succ n ih =>
    by_cases he : P (n+1)
    · exact ⟨n+1, Nat.le_refl _, he, fun _ hl _ => hl⟩
    obtain ⟨i,hi,hp⟩ := h
    have hi' : i ≤ n := by
      have : i ≠ n+1 := fun e => he (e ▸ hp)
      omega
    obtain ⟨j,hj,hq,hm⟩ := ih ⟨i,hi',hp⟩
    refine ⟨j, by omega, hq, fun l hl hr => hm l ?_ hr⟩
    have : l ≠ n+1 := fun e => he (e ▸ hr)
    omega

/-- The cubic cutoff: split the largest small divisor off t. If its
cofactor splits again, both new sides can be made larger than that divisor. -/
theorem cubic {j t : Nat} (hj : 1 ≤ j) (ht : j*j*j < t) :
    ¬ Wide j t ↔ Thin j t := by
  refine ⟨fun hw => ?_, incompatible⟩
  have hsq : j ≤ j*j := by simpa using Nat.mul_le_mul_left j hj
  have hcu : j*j ≤ j*j*j := by simpa using Nat.mul_le_mul_left (j*j) hj
  let P := fun a => 0 < a ∧ ∃ b, a ≤ b ∧ t = a*b
  obtain ⟨a,_,⟨ha,b,hab,he⟩,hm⟩ :=
    maximum (P:=P) (n:=t) ⟨1, by omega, by decide, t, by omega, by simp⟩
  have haj : a ≤ j := Nat.le_of_not_lt (fun h => hw ⟨a,b,h,hab,he⟩)
  have hb : j*j < b := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul haj h
    rw [← Nat.mul_assoc] at this
    omega
  refine ⟨a,b,ha,haj,⟨by omega,fun d hd => ?_⟩,he⟩
  obtain ⟨e,he'⟩ := hd
  by_cases h1 : d = 1
  · exact Or.inl h1
  by_cases h2 : e = 1
  · rw [h2, Nat.mul_one] at he'
    exact Or.inr he'.symm
  have hd0 : d ≠ 0 := by intro h; rw [h,Nat.zero_mul] at he'; omega
  have he0 : e ≠ 0 := by intro h; rw [h,Nat.mul_zero] at he'; omega
  have grow : ∀ u v, 1 < u → j < v → b = u*v → False := by
    intro u v hu hv hprod
    have ht' : t = a*u*v := by rw [he,hprod,Nat.mul_assoc]
    have hgt : a < a*u := by simpa using Nat.mul_lt_mul_of_pos_left hu ha
    have hle : a*u ≤ t := by rw [ht']; exact Nat.le_mul_of_pos_right _ (by omega)
    have hle' : v ≤ t := by rw [ht']; exact Nat.le_mul_of_pos_left _ (by omega)
    rcases Nat.le_total (a*u) v with h | h
    · have := hm _ hle ⟨by omega, v, h, ht'⟩
      omega
    · have := hm _ hle' ⟨by omega, a*u, h, by rw [Nat.mul_comm]; exact ht'⟩
      omega
  exfalso
  by_cases hv : j < e
  · exact grow d e (by omega) hv he'
  have hu : j < d := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.mul_le_mul h (show e ≤ j by omega)
    omega
  exact grow e d (by omega) hu (by rw [Nat.mul_comm]; exact he')

def Drop (k r j : Nat) : Prop :=
  ∃ y z : Nat, y ≤ k ∧ z ≤ k ∧ k*k + r + z*z = (k-j)*(k-j) + y*y

def Band (k r H : Nat) : Prop :=
  ∃ x y z : Nat, x ≤ k ∧ y ≤ k ∧ z ≤ k ∧ k ≤ max x y + H ∧
    k*k + r + z*z = x*x + y*y

def residual (k r j : Nat) := 2*j*k + r - j*j

private theorem res_eq {k r j : Nat} (hj : j ≤ k) :
    residual k r j + j*j = 2*j*k + r := by
  have := Nat.mul_le_mul_left j hj
  unfold residual
  rw [Nat.mul_assoc]
  omega

private theorem drop_eq {k r j : Nat} (hj : j ≤ k) :
    Drop k r j ↔ ∃ y z : Nat, y ≤ k ∧ z ≤ k ∧ y*y = residual k r j + z*z := by
  have e : (k-j)*(k-j) + 2*j*k = k*k + j*j := by
    have _hk := Nat.sub_add_cancel hj
    grind
  have ht := res_eq (r:=r) hj
  unfold Drop
  constructor <;> rintro ⟨y,z,hy,hz,h⟩ <;> exact ⟨y,z,hy,hz,by omega⟩

theorem band_iff {k r H : Nat} (hH : H ≤ k) :
    Band k r H ↔ ∃ j, j ≤ H ∧ Drop k r j := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hh,he⟩
    rcases Nat.le_total x y with h | h
    · refine ⟨k-y,by omega,x,z,hx,hz,?_⟩
      rw [show k-(k-y)=y by omega, Nat.add_comm (y*y)]
      exact he
    · refine ⟨k-x,by omega,y,z,hy,hz,?_⟩
      rw [show k-(k-x)=x by omega]
      exact he
  · rintro ⟨j,hj,y,z,hy,hz,he⟩
    exact ⟨k-j,y,z,by omega,hy,hz,by omega,he⟩

private theorem sq4 (x : Nat) : x*x%4 = 0 ∨ x*x%4 = 1 := by
  rw [Nat.mul_mod]
  have hx : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases hx with h|h|h|h <;> rw [h] <;> decide

theorem even_impossible {k r j : Nat} (hj : j ≤ k) (hr : r%4 = 2) (he : j%2 = 0) :
    ¬ Drop k r j := by
  rw [drop_eq hj]
  rintro ⟨y,z,_,_,h⟩
  have hy := sq4 y
  have hz := sq4 z
  have ht := res_eq (r:=r) hj
  obtain ⟨a,ha⟩ := Nat.dvd_of_mod_eq_zero he
  have ej : j*j = 4*(a*a) := by rw [ha]; grind
  have ek : 2*j*k = 4*(a*k) := by rw [ha]; grind
  omega

private theorem odd_res {k r j : Nat} (hj : j ≤ k) (hr : r%4 = 2) (ho : j%2 = 1) :
    residual k r j % 2 = 1 := by
  have e : j*j%2 = 1 := by rw [Nat.mul_mod,ho]
  have ht := res_eq (r:=r) hj
  rw [Nat.mul_assoc] at ht
  omega

/-- Exact threshold for fitting inside the box. The subtraction of two
squares has factors a=y-z and b=y+z. Their sum is the box constraint. -/
theorem sum_cut {j k r t a b : Nat} (hj : 1 ≤ j) (hk : 2*j+2 ≤ k)
    (hr : 0 < r) (hr' : r ≤ 2*k) (ht : t+j*j = 2*j*k+r)
    (ha : a ≤ b) (he : t = a*b) (hodd : t%2 = 1) (ho : j%2 = 1) :
    a+b ≤ 2*k ↔ j < a := by
  have ha' : a%2 = 1 := by
    by_cases h : a%2 = 0
    · rw [he,Nat.mul_mod,h,Nat.zero_mul] at hodd
      omega
    omega
  constructor
  · intro hs
    apply Nat.lt_of_not_ge
    intro h
    have hjb : j ≤ b := by
      apply Nat.le_of_not_lt
      intro hb
      have := Nat.mul_le_mul h (show b ≤ j by omega)
      have h1 := Nat.mul_le_mul_left j (show j ≤ k by omega)
      rw [Nat.mul_assoc] at ht
      omega
    have e : (j-a)*(b-j) + a*b + j*j = j*(a+b) := by
      have _h1 := Nat.sub_add_cancel h
      have _h2 := Nat.sub_add_cancel hjb
      grind
    have h2 := Nat.mul_le_mul_left j hs
    rw [Nat.mul_left_comm j 2 k] at h2
    rw [Nat.mul_assoc] at ht
    omega
  · intro h
    have h1 : j+2 ≤ a := by omega
    have h2 : j+2 ≤ b := by omega
    have e : (a-(j+2))*(b-(j+2)) + (j+2)*(a+b) = a*b + (j+2)*(j+2) := by
      have _h1 := Nat.sub_add_cancel h1
      have _h2 := Nat.sub_add_cancel h2
      grind
    apply Nat.le_of_mul_le_mul_left _ (show 0 < j+2 by omega)
    have e1 : (j+2)*(j+2) = j*j + 4*j + 4 := by grind
    have e2 : (j+2)*(2*k) = 2*j*k + 4*k := by grind
    omega

#print axioms sum_cut
#print axioms band_iff
#print axioms even_impossible
theorem odd_drop {k r j : Nat} (hk : 2*j+2 ≤ k) (hr : r%4 = 2)
    (hr' : r ≤ 2*k) (ho : j%2 = 1) :
    Drop k r j ↔ Wide j (residual k r j) := by
  have hj : j ≤ k := by omega
  have ht := res_eq (r:=r) hj
  have hodd := odd_res hj hr ho
  have cut := @sum_cut j k r (residual k r j)
  rw [drop_eq hj]
  constructor
  · rintro ⟨y,z,hy,_,he⟩
    have hz : z ≤ y := by
      apply Nat.le_of_not_lt
      intro h
      have := Nat.mul_self_lt_mul_self h
      omega
    have e : residual k r j = (y-z)*(y+z) := by
      have _h1 := Nat.sub_add_cancel hz
      have e' : y*y = (y-z)*(y+z) + z*z := by grind
      omega
    exact ⟨y-z,y+z,(@cut (y-z) (y+z) (by omega) hk (by omega) hr' ht (by omega) e hodd ho).mp
      (by omega),by omega,e⟩
  · rintro ⟨a,b,ha,hab,he⟩
    have hs := (@cut a b (by omega) hk (by omega) hr' ht hab he hodd ho).mpr ha
    have h1 : a%2 = 1 ∧ b%2 = 1 := by
      rw [he,Nat.mul_mod] at hodd
      by_cases h : a%2 = 0
      · rw [h,Nat.zero_mul] at hodd; omega
      by_cases h' : b%2 = 0
      · rw [h',Nat.mul_zero] at hodd; omega
      omega
    let y := (a+b)/2
    let z := (b-a)/2
    have e1 : y = a+z := by unfold y z; omega
    have e2 : b = y+z := by unfold y z; omega
    refine ⟨y,z,by omega,by omega,?_⟩
    show y*y = residual k r j + z*z
    rw [he,e2,e1]
    grind

theorem top {k r : Nat} (hk : 2 ≤ k) (hr : r ≤ 2*k) (he : r%4 ≠ 2) :
    Drop k r 0 := by
  rw [drop_eq (Nat.zero_le _)]
  simp only [residual, Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
  by_cases hz : r = 0
  · exact ⟨0,0,by omega,by omega,by simp [hz]⟩
  by_cases h : r%2 = 1
  · let a := r/2
    have e : r = 2*a+1 := by unfold a; omega
    refine ⟨a+1,a,by omega,by omega,?_⟩
    rw [e]
    grind
  · let a := r/4 - 1
    have e : r = 4*a+4 := by unfold a; omega
    refine ⟨a+2,a,by omega,by omega,?_⟩
    rw [e]
    grind

theorem high_res {k r j : Nat} (hk : j*j+j ≤ 2*k) (hj : j ≤ k) (hr : 0 < r) :
    j*j*j < residual k r j := by
  have ht := res_eq (r:=r) hj
  have hs := Nat.mul_le_mul_left j hk
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_left_comm j 2 k] at hs
  rw [Nat.mul_assoc] at ht
  omega

/-- The width H may vary with k. Even drops disappear. At every remaining
drop, the obstruction is a single large prime with cofactor at most j. -/
theorem boundary {k r H : Nat} (hk : 2*H+2 ≤ k) (hc : H*H+H ≤ 2*k)
    (hr : r ≤ 2*k) :
    ¬ Band k r H ↔ r%4 = 2 ∧
      ∀ j, j ≤ H → j%2 = 1 → Thin j (residual k r j) := by
  rw [band_iff (by omega : H ≤ k)]
  have big : ∀ j, j ≤ H → 0 < r → j*j*j < residual k r j := by
    intro j hj hr0
    have := Nat.mul_self_le_mul_self hj
    exact high_res (by omega) (by omega) hr0
  constructor
  · intro h
    have he : r%4 = 2 := by
      by_cases e : r%4 = 2
      · exact e
      · exact False.elim (h ⟨0,by omega,top (by omega) hr e⟩)
    refine ⟨he,fun j hj ho => ?_⟩
    apply (cubic (by omega) (big j hj (by omega))).mp
    intro hw
    exact h ⟨j,hj,(odd_drop (by omega) he hr ho).mpr hw⟩
  · rintro ⟨he,hh⟩ ⟨j,hj,h⟩
    by_cases ho : j%2 = 1
    · exact incompatible (hh j hj ho) ((odd_drop (by omega) he hr ho).mp h)
    · exact even_impossible (by omega) he (by omega) h

#print axioms odd_drop
#print axioms top
#print axioms high_res
#print axioms boundary
private theorem one {t : Nat} : Thin 1 t ↔ Prime t := by
  constructor
  · rintro ⟨a,p,h,h',hp,e⟩
    rwa [e,show a = 1 by omega,Nat.one_mul]
  · intro h
    exact ⟨1,t,by decide,by decide,h,by simp⟩

private theorem three {t : Nat} (hodd : t%2 = 1) :
    Thin 3 t ↔ Prime t ∨ ∃ q, Prime q ∧ t = 3*q := by
  constructor
  · rintro ⟨a,p,h,h',hp,e⟩
    have h2 : a ≠ 2 := by intro he; rw [e,he] at hodd; omega
    have : a = 1 ∨ a = 3 := by omega
    rcases this with h1|h3
    · left; rwa [e,h1,Nat.one_mul]
    · exact Or.inr ⟨p,hp,by rw [e,h3]⟩
  · rintro (hp|⟨q,hq,e⟩)
    · exact ⟨1,t,by decide,by decide,hp,by simp⟩
    · exact ⟨3,q,by decide,by decide,hq,e⟩

def PrimePair (u v : Nat) : Prop :=
  Prime u ∧ (Prime v ∨ ∃ q, Prime q ∧ v = 3*q)

/-- Width three, including its second prime family. -/
theorem width_three {k r : Nat} (hk : 8 ≤ k) (hr : r ≤ 2*k) :
    ¬ Band k r 3 ↔ r%4 = 2 ∧ PrimePair (2*k+r-1) (6*k+r-9) := by
  rw [boundary (by omega) (by omega) hr]
  constructor
  · rintro ⟨he,h⟩
    have h1 := one.mp (h 1 (by decide) (by decide))
    have h3 := (three (odd_res (by omega : 3 ≤ k) he (by decide))).mp
      (h 3 (by decide) (by decide))
    exact ⟨he,h1,h3⟩
  · rintro ⟨he,h1,h3⟩
    refine ⟨he,fun j hj ho => ?_⟩
    have : j = 1 ∨ j = 3 := by omega
    rcases this with rfl | rfl
    · exact one.mpr h1
    · exact (three (odd_res (by omega : 3 ≤ k) he (by decide))).mpr h3

/-- Triangle in the (u,v) plane. For the second family substitute v = 3q.
The upper bound K denotes the last complete square block included. -/
def Polygon (K u v : Nat) : Prop :=
  u+24 ≤ v ∧ v+8 ≤ u+4*K ∧ v+6 ≤ 3*u ∧ 2*u ≤ v+7 ∧
  u%2 = 1 ∧ (v+2)%8 = (3*u)%8

def Point (K u v k r : Nat) : Prop :=
  8 ≤ k ∧ k ≤ K ∧ r ≤ 2*k ∧ ¬ Band k r 3 ∧ u = 2*k+r-1 ∧ v = 6*k+r-9

theorem polygon_iff (K u v k r : Nat) :
    Point K u v k r ↔ Polygon K u v ∧ PrimePair u v ∧
      k = (v+8-u)/4 ∧ r = u+1-2*k := by
  constructor
  · rintro ⟨hk,hK,hr,h,hu,hv⟩
    obtain ⟨he,hp⟩ := (width_three hk hr).mp h
    rw [← hu,← hv] at hp
    exact ⟨by unfold Polygon; omega,hp,by omega,by omega⟩
  · rintro ⟨h,hp,hk,hr⟩
    unfold Polygon at h
    have h1 : 8 ≤ k := by omega
    have h2 : r ≤ 2*k := by omega
    have hu : u = 2*k+r-1 := by omega
    have hv : v = 6*k+r-9 := by omega
    rw [hu,hv] at hp
    exact ⟨h1,by omega,h2,(width_three h1 h2).mpr ⟨by omega,hp⟩,hu,hv⟩

theorem bijection (K u v : Nat) :
    Polygon K u v ∧ PrimePair u v ↔
    ∃ k r, Point K u v k r ∧ ∀ l s, Point K u v l s → l = k ∧ s = r := by
  constructor
  · rintro ⟨h,hp⟩
    let k := (v+8-u)/4
    let r := u+1-2*k
    refine ⟨k,r,(polygon_iff ..).mpr ⟨h,hp,rfl,rfl⟩,fun l s hls => ?_⟩
    obtain ⟨_,_,hl,hs⟩ := (polygon_iff ..).mp hls
    exact ⟨hl,by rw [hs,hl]⟩
  · rintro ⟨k,r,h,_⟩
    obtain ⟨hp,hq,_⟩ := (polygon_iff ..).mp h
    exact ⟨hp,hq⟩

#print axioms width_three
#print axioms polygon_iff
#print axioms bijection
/-- Finite controls. The first test rules out requiring two primes.
The second shows that the strict cutoff on t in cubic is sharp. -/
private theorem prime_test {p : Nat} (hp : 1 < p)
    (h : ∀ d ∈ List.range (p+1), d ∣ p → d = 1 ∨ d = p) : Prime p := by
  refine ⟨hp,fun d hd => h d (List.mem_range.mpr ?_) hd⟩
  have := Nat.le_of_dvd (by omega : 0 < p) hd
  omega

theorem second_family : ¬ Band 16 6 3 ∧ ¬ Prime 93 := by
  have h37 : Prime 37 := prime_test (by decide) (by decide)
  have h31 : Prime 31 := prime_test (by decide) (by decide)
  refine ⟨(width_three (by decide) (by decide)).mpr
    ⟨by decide,h37,Or.inr ⟨31,h31,by decide⟩⟩,fun h => ?_⟩
  have := h.2 3 (by decide)
  omega

theorem cutoff_fails : residual 14 10 5 = 5*5*5 ∧ ¬ Drop 14 10 5 ∧ ¬ Thin 5 125 := by
  refine ⟨rfl,?_,?_⟩
  · rw [odd_drop (by decide) (by decide) (by decide) (by decide)]
    rintro ⟨a,b,ha,hab,h⟩
    change 125 = a*b at h
    have ha' : a ≤ 11 := by
      apply Nat.le_of_not_lt
      intro h1
      have := Nat.mul_le_mul (show 12 ≤ a by omega) (show 12 ≤ b by omega)
      omega
    have hd : a ∣ 125 := ⟨b,h⟩
    have ht : ∀ i ∈ List.range 12, 5 < i → ¬ i ∣ 125 := by decide
    exact ht a (List.mem_range.mpr (by omega)) ha hd
  · rintro ⟨a,p,h1,h2,hp,e⟩
    have hd : a ∣ 125 := ⟨p,e⟩
    have ht : ∀ i ∈ List.range 6, i ∣ 125 → i = 1 ∨ i = 5 := by decide
    have hs : p = 125 ∨ p = 25 := by
      rcases ht a (List.mem_range.mpr (by omega)) hd with rfl|rfl <;> omega
    have hp5 : 5 ∣ p := by rcases hs with rfl|rfl <;> decide
    have := hp.2 5 hp5
    omega

theorem rescue : ¬ Band 19 6 3 ∧ Band 19 6 5 := by
  have h43 : Prime 43 := prime_test (by decide) (by decide)
  have h37 : Prime 37 := prime_test (by decide) (by decide)
  exact ⟨(width_three (by decide) (by decide)).mpr
    ⟨by decide,h43,Or.inr ⟨37,h37,by decide⟩⟩,
    ⟨14,14,5,by decide,by decide,by decide,by decide,by decide⟩⟩

#print axioms second_family
#print axioms cutoff_fails
#print axioms rescue
def Restricted (n k H : Nat) : Prop :=
  ∃ x y z : Nat, n = x^2 + y^2 - z^2 ∧ x^2 ≤ n ∧ y^2 ≤ n ∧ z^2 ≤ n ∧
    k ≤ max x y + H

private theorem box {n k : Nat} (lo : k*k ≤ n) (hi : n < (k+1)*(k+1)) (x : Nat) :
    x^2 ≤ n ↔ x ≤ k := by
  rw [Nat.pow_two]
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro he
    have := Nat.mul_self_le_mul_self (show k+1 ≤ x by omega)
    omega
  · exact fun h => Nat.le_trans (Nat.mul_self_le_mul_self h) lo

/-- Square-block form of the original bounds with the band restriction. -/
theorem bridge {n k H : Nat} (lo : k*k ≤ n) (hi : n < (k+1)*(k+1))
    (hk : 2*H+2 ≤ k) (hc : H*H+H ≤ 2*k) :
    ¬ Restricted n k H ↔ (n-k*k)%4 = 2 ∧
      ∀ j, j ≤ H → j%2 = 1 → Thin j (residual k (n-k*k) j) := by
  have es : (k+1)*(k+1) = k*k + 2*k + 1 := by grind
  have hr : n-k*k ≤ 2*k := by omega
  have hn : 0 < n := by
    have := Nat.mul_self_le_mul_self (show 1 ≤ k by omega)
    omega
  rw [← boundary hk hc hr]
  suffices Restricted n k H ↔ Band k (n-k*k) H from not_congr this
  unfold Restricted Band
  simp only [box lo hi]
  simp only [Nat.pow_two]
  constructor
  · rintro ⟨x,y,z,he,hx,hy,hz,hh⟩
    exact ⟨x,y,z,hx,hy,hz,hh,by omega⟩
  · rintro ⟨x,y,z,hx,hy,hz,hh,he⟩
    exact ⟨x,y,z,by omega,hx,hy,hz,hh⟩

#print axioms bridge
#print axioms cubic
#print axioms incompatible
end SquareBoundary
