import AdjacentSwap

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Critical.SortedTail

open Erdos845Critical Erdos845Critical.Local Erdos845Critical.Swap

theorem total_perm {xs ys : List Int} (h : List.Perm xs ys) :
    total xs=total ys := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [total_cons,ih]
  | swap a b xs => simp only [total_cons]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem subsetSums_of_sublist {xs ys : List Int} (h : xs.Sublist ys) :
    total xs∈subsetSums ys := by
  induction h with
  | slnil => simp [total,subsetSums]
  | cons a h ih => exact List.mem_append.mpr (Or.inl ih)
  | cons_cons a h ih =>
    simp only [total_cons,subsetSums,List.mem_append,List.mem_map]
    exact Or.inr ⟨_,ih,rfl⟩

/-- Reordering does not create spurious ordinary subset sums. -/
theorem subsetSums_perm_mem {xs ys : List Int} (h : List.Perm xs ys)
    {n : Int} (hn : n∈subsetSums xs) : n∈subsetSums ys := by
  obtain ⟨terms,hsub,htotal⟩ := mem_subsetSums hn
  obtain ⟨terms',hp,hs⟩ := List.exists_perm_sublist hsub h
  have hh := subsetSums_of_sublist hs
  rw [total_perm hp,htotal] at hh
  exact hh

theorem choice_mem (ws : List Int) (bs : List Bool) (hl : bs.length=ws.length) :
    chooseSum ws bs∈subsetSums ws := by
  rw [subsetSums_eq_map_chooseSum]
  apply List.mem_map.mpr
  refine ⟨bs,?_,rfl⟩
  rw [← hl]
  exact allChoices_complete bs

/-- Uniform sorted-tail transport at an actual arithmetic window.
The explicit endpoint bracket pays for every possible reserved prefix.
The sorting, adjacent gaps, and bracket are the remaining arithmetic inputs. -/
theorem actual_sorted_tail_crossing (p t d X : Nat) (r B : Int)
    (sorted : List Int) (first last : List Bool)
    (hp : 1<p) (ho : p%2=1) (hX : 0<X)
    (hd : d≤columnCount p t)
    (hsort : List.Perm sorted (actualWeights p t d (columnCount p t-d)))
    (hlf : first.length=sorted.length) (hll : last.length=sorted.length)
    (hcount : selected first=selected last) (hpacked : Packed last)
    (hB : 0≤B) (hg : GoodGaps B sorted)
    (hlo : (d*(p*t):Nat)+chooseSum sorted first≤(X:Int))
    (hhi : (X:Int)≤chooseSum sorted last) :
    ∃ n : Int, (X:Int)≤n ∧ n≤(X:Int)+B ∧
      ShortRepresentation p n ∧ ∃ z : Int, n-r=(2:Int)^d*z := by
  let k := columnCount p t
  obtain ⟨bs,hbs,z,hz⟩ := actual_prefix_residue p t d r ho
  let A := actualChoiceSum p t 0 bs
  have hA : 0≤A ∧ A≤(d*(p*t):Nat) := by
    have hh := actualChoiceSum_bounds p t 0 bs hp (by
      intro i hi
      simp only [Nat.zero_add]
      apply columnCount_minimal p t i
      omega)
    rw [hbs] at hh
    have he : ((d*(p*t):Nat):Int)=(d:Int)*(p*t:Nat) := Int.natCast_mul _ _
    rw [he]
    exact hh
  obtain ⟨cs,hcsl,_,h1,h2⟩ := fixed_cardinality_crossing sorted B ((X:Int)-A)
    first last hlf hll hcount hpacked hB hg (by omega) (by omega)
  let s := chooseSum sorted cs
  let ws := actualWeights p t d (k-d)
  have hs : s∈subsetSums ws :=
    subsetSums_perm_mem hsort (choice_mem sorted cs hcsl)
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
  have hadd : d+(k-d)=k := by omega
  have hlen : (bs++ts).length=k := by
    rw [List.length_append,hbs,htsl,hadd]
  have hmem : n∈subsetSums (actualWeights p t 0 k) := by
    rw [subsetSums_eq_map_chooseSum,actualWeights_length]
    apply List.mem_map.mpr
    refine ⟨bs++ts,?_,?_⟩
    · rw [← hlen]
      exact allChoices_complete (bs++ts)
    · exact chooseSum_actualWeights p t 0 k (bs++ts) hlen
  change (X:Int)-A≤s at h1
  change s≤(X:Int)-A+B at h2
  refine ⟨n,by omega,by omega,subsetSum_shortRepresentation p t hp ho n (by omega) hmem,?_⟩
  refine ⟨z+bitCode (windowCoeffs p t d ts.length) ts,?_⟩
  rw [Int.mul_add,hz.symm,hdiv,hs']
  change n-r=A-r+s
  omega

#print axioms total_perm
#print axioms subsetSums_of_sublist
#print axioms subsetSums_perm_mem
#print axioms choice_mem
#print axioms actual_sorted_tail_crossing

end Erdos845Critical.SortedTail
