import FiveMass
namespace Seven.Gap.Lift
set_option maxHeartbeats 6000000

/-- On either branch y = ±2 mod 25 the divided slope is 1 mod 5. -/
private theorem increment {y : Int} (h : y%25=2 ∨ y%25=23) (z : Int) :
    ∃ b : Int, F (y+25*z)-F y = 125*z+625*z*b := by
  have t : ∃ a i : Int, y=i+25*a ∧ (i=2 ∨ i= -2) := by
    rcases h with h|h
    · exact ⟨y/25,2,by omega,Or.inl rfl⟩
    · exact ⟨y/25+1,-2,by omega,Or.inr rfl⟩
  obtain ⟨a,i,rfl,e⟩ := t
  rcases e with rfl|rfl
  · refine ⟨68359375*a^6
      + 205078125*a^5*z
      + 32812500*a^5
      + 341796875*a^4*z^2
      + 82031250*a^4*z
      + 5468750*a^4
      + 341796875*a^3*z^3
      + 109375000*a^3*z^2
      + 10937500*a^3*z
      + 350000*a^3
      + 205078125*a^2*z^4
      + 82031250*a^2*z^3
      + 10937500*a^2*z^2
      + 525000*a^2*z
      + 3675*a^2
      + 68359375*a*z^5
      + 32812500*a*z^4
      + 5468750*a*z^3
      + 350000*a*z^2
      + 3675*a*z
      - 308*a
      + 9765625*z^6
      + 5468750*z^5
      + 1093750*z^4
      + 87500*z^3
      + 1225*z^2
      - 154*z
      - 5, ?_⟩
    unfold F
    grind
  · refine ⟨68359375*a^6
      + 205078125*a^5*z
      - 32812500*a^5
      + 341796875*a^4*z^2
      - 82031250*a^4*z
      + 5468750*a^4
      + 341796875*a^3*z^3
      - 109375000*a^3*z^2
      + 10937500*a^3*z
      - 350000*a^3
      + 205078125*a^2*z^4
      - 82031250*a^2*z^3
      + 10937500*a^2*z^2
      - 525000*a^2*z
      + 3675*a^2
      + 68359375*a*z^5
      - 32812500*a*z^4
      + 5468750*a*z^3
      - 350000*a*z^2
      + 3675*a*z
      + 308*a
      + 9765625*z^6
      - 5468750*z^5
      + 1093750*z^4
      - 87500*z^3
      + 1225*z^2
      + 154*z
      - 5, ?_⟩
    unfold F
    grind

private theorem raiseDigits (x : Int) (m₀ : Nat) (h : X m₀%25=2 ∨ X m₀%25=23)
    (h0 : (125:Int) ∣ 5*F x-F (X m₀)) (k : Nat) :
    ∃ m : Nat, m₀ ≤ m ∧ m+900 ≤ m₀+900*5^k ∧ m%300=m₀%300 ∧
      (125:Int)*5^k ∣ 5*F x-F (X m) := by
  induction k with
  | zero => exact ⟨m₀,by omega,by simp,rfl,by simpa using h0⟩
  | succ k ih =>
    obtain ⟨m,l,u,r,t,ht⟩ := ih
    let s := (t%5).toNat
    have hs : (s:Int) = t%5 := by unfold s; omega
    have sb : s ≤ 4 := by omega
    let w := 5^k*s
    have hw : w ≤ 5^k*4 := Nat.mul_le_mul_left _ sb
    have hm : X m%25=2 ∨ X m%25=23 := by unfold X at *; omega
    obtain ⟨b,hb⟩ := increment hm (36*5^k*s)
    refine ⟨m+900*w,by omega,?_,by omega,?_⟩
    · rw [Nat.pow_succ]
      omega
    · have he : X (m+900*w)=X m+25*(36*5^k*s) := by
        unfold X w
        simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow]
        grind
      rw [he]
      refine ⟨t/5-7*s-36*s*b,?_⟩
      have et : t=s+5*(t/5) := by omega
      rw [show 5*F x-F (X m+25*(36*5^k*s)) =
        (5*F x-F (X m))-(F (X m+25*(36*5^k*s))-F (X m)) by omega,ht,hb]
      conv => lhs; rw [et]
      rw [Int.pow_succ]
      grind

private theorem base {a v : Nat} (ha : a=20 ∨ a=21 ∨ a=22) (hv : v=19 ∨ v=23) :
    ∃ b : Nat, b < 300 ∧ b%25=v ∧ D (b%60) 7=5*D a 7 ∧
      Int.gcd 5 (D a 7)=1 := by
  rcases ha with rfl|rfl|rfl <;> rcases hv with rfl|rfl
  · exact ⟨44,by decide⟩
  · exact ⟨248,by decide⟩
  · exact ⟨19,by decide⟩
  · exact ⟨73,by decide⟩
  · exact ⟨94,by decide⟩
  · exact ⟨198,by decide⟩

private theorem start {x y : Int} (a : x%25=0 ∨ x%25=1 ∨ x%25=24)
    (b : y%25=2 ∨ y%25=23) : (125:Int) ∣ 5*F x-F y := by
  have h : (25:Int) ∣ F x := by
    unfold F
    apply Int.dvd_mul_of_dvd_left
    apply Int.dvd_mul_of_dvd_left
    rcases a with a|a|a
    · exact Int.dvd_mul_of_dvd_left (by omega : (25:Int) ∣ x)
    · rw [show x^2-1=(x-1)*(x+1) by grind]
      exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_left (by omega : (25:Int) ∣ x-1))
    · rw [show x^2-1=(x-1)*(x+1) by grind]
      exact Int.dvd_mul_of_dvd_right (Int.dvd_mul_of_dvd_right (by omega : (25:Int) ∣ x+1))
  apply Int.dvd_sub (Int.mul_dvd_mul (Int.dvd_refl 5) h)
  have t : ∃ z i : Int, y=i+25*z ∧ (i=2 ∨ i= -2) := by
    rcases b with b|b
    · exact ⟨y/25,2,by omega,Or.inl rfl⟩
    · exact ⟨y/25+1,-2,by omega,Or.inr rfl⟩
  obtain ⟨z,i,rfl,e⟩ := t
  obtain ⟨w,hw⟩ := increment (y:=i) (by omega) z
  have fi : F i = 0 := by rcases e with rfl|rfl <;> decide
  rw [fi,Int.sub_zero] at hw
  exact ⟨z+5*z*w,by rw [hw]; grind⟩

private theorem poly (n : Nat) : (P n 7 : Int) = F (X n) := by
  simp only [P, Int.natCast_mul, Int.natCast_add, Int.natCast_zero, Int.natCast_one]
  unfold F X
  grind

private theorem transport {n m k : Nat} (hd : D (m%60) 7=5*D (n%60) 7)
    (hg : Int.gcd 5 (D (n%60) 7)=1) (he : (125:Int)*5^k ∣ 5*F (X n)-F (X m)) :
    (5:Int)^k ∣ (M n 7:Int)-M m 7 := by
  rw [← poly,← poly,correction,correction,mod60,mod60 m,hd] at he
  simp only [Int.natCast_mul] at he
  have t : (5:Int)*5^k ∣ 5*((D (n%60) 7:Int)*((M n 7:Int)-M m 7)) := by
    apply Int.dvd_trans (Int.mul_dvd_mul (by decide : (5:Int) ∣ 125) (Int.dvd_refl _))
    rw [show 5*((D (n%60) 7:Int)*((M n 7:Int)-M m 7)) = 5*((D (n%60) 7:Int)*M n 7) - 5*(D (n%60) 7:Int)*M m 7 by grind]
    exact he
  have d := Int.dvd_gcd_mul_iff_dvd_mul.mpr (Int.dvd_of_mul_dvd_mul_left (by decide : (5:Int)≠0) t)
  rw [Int.gcd_pow_left_of_gcd_eq_one hg] at d
  simpa using d

/-- On each exceptional residue pair, arbitrarily high 5-adic agreement
of the actual LCMs is compatible with disjointness and the real cone.
The constructed LCMs are unequal. -/
theorem sixBranches (a v : Nat) (ha : a=20 ∨ a=21 ∨ a=22) (hv : v=19 ∨ v=23)
    (k N : Nat) :
    ∃ n m : Nat, N ≤ n ∧ n+7 ≤ m ∧ n%25=a ∧ m%25=v ∧
      D (m%60) 7=5*D (n%60) 7 ∧ 13*X n ≤ 10*X m ∧ 3*X m ≤ 4*X n ∧
      (125:Int)*5^k ∣ 5*F (X n)-F (X m) ∧
      (5:Int)^k ∣ (M n 7:Int)-M m 7 ∧ M m 7 ≠ M n 7 := by
  obtain ⟨b,hb,r,hd,hg⟩ := base ha hv
  let t := N+5^k
  let n := 300000*t+a
  let m₀ := 390300*t+b
  have hp : 0 < 5^k := Nat.pow_pos (by decide)
  have hn : n%60=a := by unfold n; omega
  have h₀ : X m₀%25=2 ∨ X m₀%25=23 := by unfold X m₀; omega
  have h₁ : X n%25=0 ∨ X n%25=1 ∨ X n%25=24 := by unfold X n; omega
  obtain ⟨m,l,u,s,e⟩ := raiseDigits (X n) m₀ h₀ (start h₁ h₀) k
  have eq : D (m%60) 7=5*D (n%60) 7 := by
    rw [hn,show m%60=b%60 by unfold m₀ at s; omega]
    exact hd
  have hs : n+7 ≤ m := by unfold n m₀ t at *; omega
  refine ⟨n,m,by unfold n t; omega,hs,by unfold n; omega,by unfold m₀ at s; omega,
    eq,?_,?_,e,transport eq (by rw [hn]; exact hg) e,?_⟩
  · unfold X n
    unfold m₀ t at l
    unfold t
    omega
  · unfold X n
    unfold m₀ t at u
    unfold t
    omega
  · intro c
    obtain ⟨f,hx,hy,_⟩ := collisionData (show Five n m from ⟨hs,c,eq⟩)
    have h := (stripError hx hy f).1
    have j : 13*X n ≤ 10*X m := by unfold X n t; unfold m₀ t at l; omega
    have d := monoPow (by omega : 0 ≤ 13*X n) j 7
    rw [Int.mul_pow,Int.mul_pow] at d
    have := Int.pow_pos (by omega : 0<X n) (m:=7)
    omega

private theorem splitModulus (B : Nat) (hp : 0 < B) :
    ∃ k t : Nat, B=5^k*t ∧ ¬ 5 ∣ t := by
  induction B using Nat.strongRecOn with
  | ind B ih =>
    by_cases e : 5 ∣ B
    · obtain ⟨b,rfl⟩ := e
      obtain ⟨k,t,h,u⟩ := ih b (by omega) (by omega)
      exact ⟨k+1,t,by rw [h]; grind,u⟩
    exact ⟨0,B,by simp,e⟩

/-- A positive common dilation that preserves the prescribed 5-adic digits. -/
private theorem dilate (t : Nat) (ht : ¬ 5 ∣ t) (k : Nat) :
    ∃ l w : Nat, 12*t ∣ l ∧ l = 1+5^(k+1)*w := by
  induction k with
  | zero =>
    have h : (12*t)^4%5=1 := by
      have e : t%5=1 ∨ t%5=2 ∨ t%5=3 ∨ t%5=4 := by omega
      have m : (12*t)^4%5 = ((12*t)%5)^4%5 := by
        rw [← Nat.pow_mod]
      rw [m,Nat.mul_mod 12 t]
      rcases e with e|e|e|e <;> rw [e] <;> decide
    refine ⟨(12*t)^4,(12*t)^4/5,?_,by rw [Nat.pow_one]; omega⟩
    exact ⟨(12*t)^3,by grind⟩
  | succ k ih =>
    obtain ⟨l,w,e,h⟩ := ih
    let u := 5^k*w
    have v : l=1+5*u := by unfold u; rw [h]; grind
    refine ⟨l^5,w*(1+10*u+50*u^2+125*u^3+125*u^4),
      Nat.dvd_trans e ⟨l^4,by grind⟩,?_⟩
    rw [v]
    unfold u
    grind

private theorem preserve (x l w : Int) (k : Nat) (h : l = 1+125*5^k*w) :
    (125:Int)*5^k ∣ F (l*x)-F x := by
  have t (a b : Int) (d : (125:Int)*5^k ∣ a-b) (i : Nat) :
      (125:Int)*5^k ∣ a^i-b^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show a^(i+1)-b^(i+1)=a^i*(a-b)+(a^i-b^i)*b by grind]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_right d) (Int.dvd_mul_of_dvd_left ih)
  have e : (125:Int)*5^k ∣ l*x-x := ⟨w*x,by rw [h]; grind⟩
  rw [show F (l*x)-F x = ((l*x)^7-x^7)-14*((l*x)^5-x^5)+49*((l*x)^3-x^3)-36*(l*x-x)
    by unfold F; grind]
  exact Int.dvd_sub (Int.dvd_add (Int.dvd_sub (t _ _ e 7)
    (Int.dvd_mul_of_dvd_right (t _ _ e 5))) (Int.dvd_mul_of_dvd_right (t _ _ e 3)))
    (Int.dvd_mul_of_dvd_right e)

private theorem move (n l t w : Nat) (hl : 12*t ∣ l) (h : l=1+125*w) :
    ∃ n' : Nat, X n' = (l:Int)*X n ∧ n'%25=n%25 ∧ n'%12=8 ∧ t ∣ M n' 7 := by
  have j : 4 ≤ l*(n+4) := by
    have := Nat.mul_le_mul_right (n+4) (by omega : 1 ≤ l)
    omega
  let b := l*(n+4)-4
  have e : b+4=l*(n+4) := by unfold b; omega
  have r : 12*t ∣ b+4 := by rw [e]; exact Nat.dvd_trans hl (Nat.dvd_mul_right ..)
  have v := Nat.dvd_trans (Nat.dvd_mul_right 12 t) r
  refine ⟨b,?_,?_,by omega,?_⟩
  · unfold X
    rw [show (b:Int)+4=((b+4:Nat):Int) by omega,e,Int.natCast_mul]
    simp
  · have : b+4=(n+4)+125*(w*(n+4)) := by rw [e,h]; grind
    omega
  exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left t 12) r)
    ((universal b 7 _).mp (Nat.dvd_refl _) 4 (by decide) (by decide))

private theorem combine {t k : Nat} {x : Int} (ht : ¬ 5 ∣ t)
    (a : (5:Int)^k ∣ x) (b : (t:Int) ∣ x) : ((5^k*t:Nat):Int) ∣ x := by
  have hg : Int.gcd 5 t = 1 := by
    have e : Nat.gcd 5 t = 1 := by
      have g := Nat.gcd_dvd_left 5 t
      have u := Nat.gcd_dvd_right 5 t
      have := Nat.le_of_dvd (by decide : 0 < 5) g
      generalize Nat.gcd 5 t = d at *
      have : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
    simpa [Int.gcd] using e
  obtain ⟨w,rfl⟩ := b
  have u := Int.dvd_gcd_mul_iff_dvd_mul.mpr a
  rw [Int.gcd_pow_left_of_gcd_eq_one hg] at u
  have v : (5:Int)^k ∣ w := by simpa using u
  rw [Int.natCast_mul,Int.natCast_pow,Int.mul_comm _ (t:Int)]
  exact Int.mul_dvd_mul (Int.dvd_refl _) v

/-- Even an arbitrary fixed modulus on the actual LCMs, the correction
ratio and the real cone together cannot eliminate any of the six branches. -/
theorem fixedModulus (a v : Nat) (ha : a=20 ∨ a=21 ∨ a=22) (hv : v=19 ∨ v=23)
    (B N : Nat) (hp : 0<B) :
    ∃ n m : Nat, N ≤ n ∧ n+7 ≤ m ∧ n%25=a ∧ m%25=v ∧
      D (m%60) 7=5*D (n%60) 7 ∧ 13*X n ≤ 10*X m ∧ 3*X m ≤ 4*X n ∧
      (B:Int) ∣ (M n 7:Int)-M m 7 ∧ M m 7 ≠ M n 7 := by
  obtain ⟨k,t,rfl,ht⟩ := splitModulus B hp
  obtain ⟨n,m,hN,hdis,r,s,_,lo,up,e,_,_⟩ := sixBranches a v ha hv k N
  obtain ⟨l,w,hl,h⟩ := dilate t ht (k+2)
  rw [show 5^(k+2+1)*w=125*(5^k*w) by grind] at h
  obtain ⟨i,hi,ri,si,ui⟩ := move n l t _ hl h
  obtain ⟨j,hj,rj,sj,uj⟩ := move m l t _ hl h
  have rtest : ∀ u : Fin 60, u.val%12=8 →
      ((u.val%5 ≤ 2 → D u.val 7=36) ∧ (3 ≤ u.val%5 → D u.val 7=180)) := by decide
  have di := (rtest ⟨i%60,by omega⟩ (by change i%60%12=8; omega)).1
    (by change i%60%5 ≤ 2; omega)
  have dj := (rtest ⟨j%60,by omega⟩ (by change j%60%12=8; omega)).2
    (by change 3 ≤ j%60%5; omega)
  change D (i%60) 7=36 at di
  change D (j%60) 7=180 at dj
  have hd : D (j%60) 7=5*D (i%60) 7 := by rw [di,dj]
  have lp : (1:Int) ≤ l := by omega
  have v1 := Int.mul_le_mul_of_nonneg_right lp (by unfold X; omega : 0 ≤ X n)
  have v2 := Int.mul_le_mul_of_nonneg_left (by unfold X; omega : X n+7 ≤ X m)
    (by omega : 0 ≤ (l:Int))
  rw [Int.mul_add] at v2
  have h1 : N ≤ i := by unfold X at *; omega
  have h2 : i+7 ≤ j := by unfold X at *; omega
  have h3 : 13*X i ≤ 10*X j := by
    rw [hi,hj,Int.mul_left_comm 13,Int.mul_left_comm 10]
    exact Int.mul_le_mul_of_nonneg_left lo (by omega)
  refine ⟨i,j,h1,h2,ri.trans r,rj.trans s,hd,h3,?_,?_,?_⟩
  · rw [hi,hj,Int.mul_left_comm 3,Int.mul_left_comm 4]
    exact Int.mul_le_mul_of_nonneg_left up (by omega)
  · apply combine ht _ (Int.dvd_sub (Int.ofNat_dvd.mpr ui) (Int.ofNat_dvd.mpr uj))
    apply transport hd (by rw [di]; decide)
    have hl' : (l:Int) = 1+125*5^k*w := by
      rw [h,Int.natCast_add,Int.natCast_mul,Int.natCast_mul,Int.natCast_pow]
      grind
    rw [hi,hj,show 5*F (l*X n)-F (l*X m) =
      (5*F (X n)-F (X m))+5*(F (l*X n)-F (X n))-(F (l*X m)-F (X m)) by grind]
    exact Int.dvd_sub (Int.dvd_add e (Int.dvd_mul_of_dvd_right (preserve _ _ _ k hl')))
      (preserve _ _ _ k hl')
  · intro c
    obtain ⟨f,hx,hy,_⟩ := collisionData (show Five i j from ⟨h2,c,hd⟩)
    have u := (stripError hx hy f).1
    have d := monoPow (by omega : 0 ≤ 13*X i) h3 7
    rw [Int.mul_pow,Int.mul_pow] at d
    have := Int.pow_pos (by omega : 0<X i) (m:=7)
    omega

#print axioms sixBranches
#print axioms fixedModulus
end Seven.Gap.Lift
