import WindowFamily

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Critical.Local

open Erdos845Critical

/-- Odd coefficients encode every residue, constructively by successive parity. -/
theorem bitCode_surjective (cs : List Int) (r : Int)
    (ho : ∀ c ∈ cs, c%2=1) :
    ∃ bs : List Bool, bs.length=cs.length ∧
      ∃ z : Int, bitCode cs bs-r=(2:Int)^cs.length*z := by
  induction cs generalizing r with
  | nil =>
    exact ⟨[],rfl,-r,by simp [bitCode]⟩
  | cons c cs ih =>
    have hc := ho c (by simp)
    have ht : ∀ u ∈ cs, u%2=1 := fun u hu => ho u (by simp [hu])
    by_cases hr : r%2=0
    · obtain ⟨bs,hl,z,hz⟩ := ih (r/2) ht
      have hh : r=2*(r/2) := by omega
      refine ⟨false::bs,by simpa using hl,z,?_⟩
      have he : bitCode (c::cs) (false::bs)=2*bitCode cs bs := by
        simp [bitCode]
      have hp : ((2:Int)^cs.length*2)*z=2*((2:Int)^cs.length*z) := by ac_rfl
      rw [he,List.length_cons,Int.pow_succ,hp]
      omega
    · obtain ⟨bs,hl,z,hz⟩ := ih ((r-c)/2) ht
      have hh : r-c=2*((r-c)/2) := by omega
      refine ⟨true::bs,by simpa using hl,z,?_⟩
      have he : bitCode (c::cs) (true::bs)=c+2*bitCode cs bs := by
        simp [bitCode]
      have hp : ((2:Int)^cs.length*2)*z=2*((2:Int)^cs.length*z) := by ac_rfl
      rw [he,List.length_cons,Int.pow_succ,hp]
      omega

theorem actual_prefix_residue (p t d : Nat) (r : Int) (ho : p%2=1) :
    ∃ bs : List Bool, bs.length=d ∧
      ∃ z : Int, actualChoiceSum p t 0 bs-r=(2:Int)^d*z := by
  obtain ⟨bs,hl,z,hz⟩ := bitCode_surjective (windowCoeffs p t 0 d) r
    (windowCoeffs_odd p t 0 d ho)
  rw [windowCoeffs_length] at hl hz
  have he := bitCode_eq_actualChoiceSum p t 0 bs
  simp only [Int.pow_zero,Int.one_mul,hl] at he
  rw [he] at hz
  exact ⟨bs,hl,z,hz⟩

theorem choice_append (p t a : Nat) (xs ys : List Bool) :
    actualChoiceSum p t a (xs++ys)=actualChoiceSum p t a xs+
      actualChoiceSum p t (a+xs.length) ys := by
  induction xs generalizing a with
  | nil => simp [actualChoiceSum]
  | cons b xs ih =>
    simp only [List.cons_append,actualChoiceSum,List.length_cons,ih]
    have he : (a+1)+xs.length=a+(xs.length+1) := by omega
    rw [he]
    omega

theorem zero_subset (ws : List Int) : 0∈subsetSums ws := by
  induction ws with
  | nil => simp [subsetSums]
  | cons w ws ih =>
    exact List.mem_append.mpr (Or.inl ih)

theorem allChoices_complete (bs : List Bool) : bs∈allChoices bs.length := by
  induction bs with
  | nil => simp [allChoices]
  | cons b bs ih =>
    cases b
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨bs,ih,rfl⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨bs,ih,rfl⟩))

/-- A monotone prefix crossing supplies a subset within one maximal weight. -/
theorem fill_interval (ws : List Int) (A X B : Int) (hB : 0<B)
    (hA : A≤X) (hX : X≤A+total ws)
    (hw : ∀ w∈ws, 0≤w ∧ w<B) :
    ∃ s : Int, s∈subsetSums ws ∧ X≤A+s ∧ A+s<X+B := by
  induction ws generalizing A with
  | nil =>
    simp only [total_nil,Int.add_zero] at hX
    exact ⟨0,zero_subset [],by omega,by omega⟩
  | cons w ws ih =>
    have hw0 := hw w (by simp)
    have ht : ∀ u∈ws, 0≤u ∧ u<B := fun u hu => hw u (by simp [hu])
    have hx : X≤(A+w)+total ws := by
      rw [total_cons] at hX
      omega
    by_cases h : X≤A+w
    · refine ⟨w,?_,h,by omega⟩
      change w∈subsetSums ws++(subsetSums ws).map (w+·)
      apply List.mem_append.mpr
      exact Or.inr (List.mem_map.mpr ⟨0,zero_subset ws,by simp⟩)
    · obtain ⟨s,hs,hl,hu⟩ := ih (A+w) (by omega) hx ht
      refine ⟨w+s,?_,by omega,by omega⟩
      change w+s∈subsetSums ws++(subsetSums ws).map (w+·)
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨s,hs,rfl⟩))

/-- Locate a crossing even when the arithmetic center has long plateaus. -/
theorem center_crossing (p Y t n : Nat) (hl : actualWindowSum p t≤Y)
    (hu : Y<actualWindowSum p (t+n+1)) :
    ∃ u : Nat, t≤u ∧ actualWindowSum p u≤Y ∧
      Y<actualWindowSum p (u+1) := by
  induction n generalizing t with
  | zero => exact ⟨t,Nat.le_refl _,hl,by simpa using hu⟩
  | succ n ih =>
    by_cases h : Y<actualWindowSum p (t+1)
    · exact ⟨t,Nat.le_refl _,hl,h⟩
    · have he : t+(n+1)+1=(t+1)+n+1 := by omega
      rw [he] at hu
      obtain ⟨u,h1,h2,h3⟩ := ih (t+1) (by omega) hu
      exact ⟨u,by omega,h2,h3⟩

theorem center_lower (p t : Nat) (hp : 1<p) :
    columnCount p t*t≤actualWindowSum p t :=
  windowSum_lower p t (columnCount p t) hp

theorem center_upper (p t : Nat) (hp : 1<p) :
    actualWindowSum p t≤columnCount p t*(p*t) :=
  windowSum_upper p t (columnCount p t) hp (columnCount_minimal p t)

theorem local_scale (p X T : Nat) (hp : 1<p) (ho : p%2=1)
    (hT : 0<T) (hk : 4*p≤columnCount p T)
    (hX : actualWindowSum p T≤4*X) :
    ∃ t : Nat, 0<t ∧ 4*p≤columnCount p t ∧
      2*X<actualWindowSum p t ∧ actualWindowSum p t≤4*X := by
  have hu : 0<T+4*X+1 := by omega
  have hku := columnCount_ge_two p (T+4*X+1) hp ho hu
  have hh := Nat.mul_le_mul_right (T+4*X+1)
    (show 1≤columnCount p (T+4*X+1) by omega)
  have hlow := center_lower p (T+4*X+1) hp
  rw [Nat.one_mul] at hh
  obtain ⟨t,ht,hc,hnext⟩ := center_crossing p (4*X) T (4*X) hX (by omega)
  have htp : 0<t := by omega
  have hkt := Nat.le_trans hk (columnCount_mono p T t ht)
  have hstep := actualWindowSum_step_dyadic p t t hp ho htp (by omega)
  have h4 := Nat.le_trans (Nat.mul_le_mul_right t hkt) (center_lower p t hp)
  exact ⟨t,htp,hkt,by omega,hc⟩

/-- Reserve d low columns for an arbitrary residue, then fill using the
remaining columns. All representations use the same actual smooth window. -/
theorem residue_at_scale (p t X d : Nat) (r : Int)
    (hp : 1<p) (ho : p%2=1) (ht : 0<t) (hX : 0<X)
    (_hk : 4*p≤columnCount p t)
    (hc1 : 2*X<actualWindowSum p t) (hc2 : actualWindowSum p t≤4*X)
    (hd : 4*p*d≤columnCount p t) :
    ∃ n : Int, (X:Int)≤n ∧ n<(X+p*t : Nat) ∧
      ShortRepresentation p n ∧ ∃ z : Int, n-r=(2:Int)^d*z := by
  let k := columnCount p t
  have hd' : d≤k := by
    have hm := Nat.mul_le_mul_right d (show 1≤4*p by omega)
    rw [Nat.one_mul] at hm
    exact Nat.le_trans hm hd
  have hlow : k*t≤actualWindowSum p t := center_lower p t hp
  have hm := Nat.mul_le_mul_right t hd
  have he : 4*(d*(p*t))=4*p*d*t := by ac_rfl
  rw [← he] at hm
  have hdp : d*(p*t)≤X := by
    change 4*(d*(p*t))≤k*t at hm
    omega
  obtain ⟨bs,hbs,z,hz⟩ := actual_prefix_residue p t d r ho
  let A := actualChoiceSum p t 0 bs
  have hA : 0≤A ∧ A≤(d*(p*t) : Nat) := by
    have hh := actualChoiceSum_bounds p t 0 bs hp (by
      intro i hi
      simp only [Nat.zero_add]
      apply columnCount_minimal p t i
      omega)
    rw [hbs] at hh
    have hcast : ((d*(p*t) : Nat):Int)=(d:Int)*(p*t : Nat) := Int.natCast_mul _ _
    rw [hcast]
    exact hh
  let ws := actualWeights p t d (k-d)
  have hsum := total_actualWeights_prefix p t d (k-d)
  have hadd : d+(k-d)=k := by omega
  rw [hadd] at hsum
  have hsum' : total ws+(windowSum p t d:Int)=(actualWindowSum p t:Int) := hsum
  have hpre := windowSum_upper p t d hp (fun i hi => columnCount_minimal p t i (by omega))
  have hBnat : 0<p*t := Nat.mul_pos (by omega) ht
  have hB : (0:Int)<(p*t:Nat) := by omega
  have hw : ∀ w∈ws, 0≤w ∧ w<(p*t : Nat) := by
    intro w hw
    have hh := actualWeights_bounds p t d (k-d) hp
      (fun i hi => columnCount_minimal p t (d+i) (by omega)) w hw
    omega
  obtain ⟨s,hs,hsl,hsu⟩ := fill_interval ws A (X:Int) (p*t:Nat) hB
    (by omega) (by omega) hw
  rw [subsetSums_eq_map_chooseSum] at hs
  obtain ⟨ts,hts,hes⟩ := List.mem_map.mp hs
  have htsl := allChoices_member_length ws.length ts hts
  have hlw : ws.length=k-d := actualWeights_length p t d (k-d)
  rw [hlw] at htsl
  have htail := chooseSum_actualWeights p t d (k-d) ts htsl
  have hs' : actualChoiceSum p t d ts=s := htail.symm.trans hes
  have hdiv := bitCode_eq_actualChoiceSum p t d ts
  let n := actualChoiceSum p t 0 (bs++ts)
  have hn : n=A+s := by
    dsimp only [n,A]
    rw [choice_append,Nat.zero_add,hbs,hs']
  have hlen : (bs++ts).length=k := by
    rw [List.length_append,hbs,htsl,hadd]
  have hmem : n∈subsetSums (actualWeights p t 0 k) := by
    rw [subsetSums_eq_map_chooseSum,actualWeights_length]
    apply List.mem_map.mpr
    refine ⟨bs++ts,?_,?_⟩
    · rw [← hlen]
      exact allChoices_complete (bs++ts)
    · exact chooseSum_actualWeights p t 0 k (bs++ts) hlen
  refine ⟨n,by omega,by omega,subsetSum_shortRepresentation p t hp ho n (by omega) hmem,?_⟩
  refine ⟨z+bitCode (windowCoeffs p t d ts.length) ts,?_⟩
  rw [Int.mul_add,hz.symm,hdiv,hs']
  change n-r=A-r+s
  omega

theorem nat_le_two_pow (k : Nat) : k≤2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hp : 0<2^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

theorem global_column_comparison (p t X : Nat) (ht : 0<t)
    (hX : X≤columnCount p t*(p*t)) :
    columnCount p X≤3*columnCount p t := by
  let k := columnCount p t
  have hpow : p*t≤2^k := columnCount_covers p t
  have hp : p≤2^k := Nat.le_trans
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left p (show 1≤t by omega)) hpow
  have hk := nat_le_two_pow k
  have hprod : p*X≤2^k*(2^k*2^k) := by
    calc
      p*X ≤ p*(k*(p*t)) := Nat.mul_le_mul_left p hX
      _ ≤ p*(k*2^k) := Nat.mul_le_mul_left p (Nat.mul_le_mul_left k hpow)
      _ ≤ p*(2^k*2^k) := Nat.mul_le_mul_left p (Nat.mul_le_mul_right (2^k) hk)
      _ ≤ _ := Nat.mul_le_mul_right (2^k*2^k) hp
  have he : 2^k*(2^k*2^k)=2^(3*k) := by
    rw [← Nat.pow_add,← Nat.pow_add]
    congr 1
    omega
  rw [he] at hprod
  by_cases h : columnCount p X≤3*k
  · exact h
  · have hh := columnCount_minimal p X (3*k) (by omega)
    omega

/-- Uniform short-interval residue coverage for the strict critical spread.
The interval width times the global binary column count is O(pX).
All residue classes modulo 2^d occur when 12*p*d is below that count. -/
theorem critical_local_residue_coverage (p X : Nat) (hp : 1<p) (ho : p%2=1)
    (hX : 0<X) (hstart : actualWindowSum p (2^(4*p))≤4*X) :
    ∃ H : Nat, 0<H ∧ H*columnCount p X≤12*p*X ∧
      ∀ d : Nat, 12*p*d≤columnCount p X → ∀ r : Int,
        ∃ n : Int, (X:Int)≤n ∧ n<(X+H : Nat) ∧
          ShortRepresentation p n ∧ ∃ z : Int, n-r=(2:Int)^d*z := by
  have hT : 0<2^(4*p) := Nat.pow_pos (by decide)
  have ha : 2^(4*p)<p*2^(4*p) := by
    simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp hT
  have hk : 4*p≤columnCount p (2^(4*p)) := by
    have hh := (active_column_iff_count p (2^(4*p)) (4*p)).mp ha
    omega
  obtain ⟨t,ht,hkt,hc1,hc2⟩ := local_scale p X (2^(4*p)) hp ho hT hk hstart
  have hup := center_upper p t hp
  have hc : columnCount p X≤3*columnCount p t :=
    global_column_comparison p t X ht (by omega)
  have hlow := center_lower p t hp
  have hprod := Nat.mul_le_mul_left p (Nat.le_trans hlow hc2)
  have hw := Nat.mul_le_mul_left (p*t) hc
  have he : (p*t)*(3*columnCount p t)=3*(p*(columnCount p t*t)) := by ac_rfl
  rw [he] at hw
  have hw' : (p*t)*columnCount p X≤12*p*X := by
    calc
      _ ≤ 3*(p*(columnCount p t*t)) := hw
      _ ≤ 3*(p*(4*X)) := Nat.mul_le_mul_left 3 hprod
      _ = (3*4)*p*X := by ac_rfl
      _ = _ := rfl
  refine ⟨p*t,Nat.mul_pos (by omega) ht,hw',?_⟩
  intro d hd r
  have he' : 12*p*d=3*(4*p*d) := by
    calc
      _ = (3*4)*p*d := rfl
      _ = _ := by ac_rfl
  rw [he'] at hd
  exact residue_at_scale p t X d r hp ho ht hX hkt hc1 hc2 (by omega)

#print axioms bitCode_surjective
#print axioms actual_prefix_residue
#print axioms choice_append
#print axioms fill_interval
#print axioms center_crossing
#print axioms local_scale
#print axioms residue_at_scale
#print axioms global_column_comparison
#print axioms critical_local_residue_coverage

end Erdos845Critical.Local
