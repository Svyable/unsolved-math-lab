import LocalResidues

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Critical.Swap

open Erdos845Critical

/-- Number of selected positions, not the number of different values. -/
def selected : List Bool → Nat
  | [] => 0
  | false::bs => selected bs
  | true::bs => selected bs+1

/-- All false bits precede all true bits. -/
def Packed : List Bool → Prop
  | [] => True
  | false::bs => Packed bs
  | true::bs => ∀ b∈bs, b=true

inductive Advance : List Bool → List Bool → Prop
  | here (bs : List Bool) : Advance (true::false::bs) (false::true::bs)
  | there (b : Bool) {xs ys : List Bool} : Advance xs ys → Advance (b::xs) (b::ys)

def GapFrom (B a : Int) : List Int → Prop
  | [] => True
  | b::ws => 0<b-a ∧ b-a≤B ∧ GapFrom B b ws

def GoodGaps (B : Int) : List Int → Prop
  | [] => True
  | a::ws => GapFrom B a ws

theorem selected_le_length (bs : List Bool) : selected bs≤bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [selected,List.length_cons] <;> omega

theorem all_true_count (bs : List Bool) (h : ∀ b∈bs, b=true) :
    selected bs=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    subst b
    have ht := ih (fun b hb => h b (by simp [hb]))
    simp only [selected,List.length_cons,ht]

theorem all_true_replicate (bs : List Bool) (h : ∀ b∈bs, b=true) :
    bs=List.replicate bs.length true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := h b (by simp)
    subst b
    have ht := ih (fun b hb => h b (by simp [hb]))
    exact congrArg (List.cons true) ht

/-- A packed bitword is determined by length and selected count. -/
theorem packed_canonical (bs : List Bool) (h : Packed bs) :
    bs=List.replicate (bs.length-selected bs) false ++
      List.replicate (selected bs) true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · have hle := selected_le_length bs
      have hc := ih h
      simp only [selected,List.length_cons]
      have he : bs.length+1-selected bs=(bs.length-selected bs)+1 := by omega
      rw [he,List.replicate_succ]
      exact congrArg (List.cons false) hc
    · have hall : ∀ b∈bs, b=true := h
      have hc := all_true_count bs hall
      simp only [selected,List.length_cons,hc,Nat.sub_self,List.replicate_zero,List.nil_append,List.replicate_succ]
      exact congrArg (List.cons true) (all_true_replicate bs hall)

theorem packed_unique (xs ys : List Bool) (hx : Packed xs) (hy : Packed ys)
    (hl : xs.length=ys.length) (hc : selected xs=selected ys) : xs=ys := by
  calc
    xs = List.replicate (xs.length-selected xs) false ++
        List.replicate (selected xs) true := packed_canonical xs hx
    _ = List.replicate (ys.length-selected ys) false ++
        List.replicate (selected ys) true := by rw [hl,hc]
    _ = ys := (packed_canonical ys hy).symm

theorem advance_or_packed (bs : List Bool) :
    Packed bs ∨ ∃ cs, Advance bs cs := by
  induction bs with
  | nil => exact Or.inl trivial
  | cons b bs ih =>
    rcases ih with hp|⟨cs,hs⟩
    · cases b
      · exact Or.inl hp
      · cases bs with
        | nil => exact Or.inl (by simp [Packed])
        | cons c cs =>
          cases c
          · exact Or.inr ⟨false::true::cs,Advance.here cs⟩
          · apply Or.inl
            intro d hd
            rcases List.mem_cons.mp hd with he|he
            · exact he
            · exact hp d he
    · exact Or.inr ⟨b::cs,Advance.there b hs⟩

theorem advance_length {xs ys : List Bool} (h : Advance xs ys) :
    xs.length=ys.length := by
  induction h with
  | here bs => rfl
  | there b h ih => simp only [List.length_cons,ih]

theorem advance_selected {xs ys : List Bool} (h : Advance xs ys) :
    selected xs=selected ys := by
  induction h with
  | here bs => rfl
  | there b h ih => cases b <;> simp only [selected,ih]

theorem gaps_tail (B a : Int) (ws : List Int) (h : GoodGaps B (a::ws)) :
    GoodGaps B ws := by
  cases ws with
  | nil => exact trivial
  | cons b ws => exact h.2.2

/-- Each actual adjacent swap increases the sum by at most the largest gap. -/
theorem advance_value {xs ys : List Bool} (h : Advance xs ys)
    (ws : List Int) (B : Int) (hl : xs.length=ws.length)
    (hg : GoodGaps B ws) :
    0<chooseSum ws ys-chooseSum ws xs ∧ chooseSum ws ys-chooseSum ws xs≤B := by
  induction h generalizing ws with
  | here bs =>
    cases ws with
    | nil => simp at hl
    | cons a ws =>
      cases ws with
      | nil => simp at hl
      | cons b ws =>
        have hh : 0<b-a ∧ b-a≤B ∧ GapFrom B b ws := hg
        simp [chooseSum] <;> omega
  | there b h ih =>
    cases ws with
    | nil => simp at hl
    | cons a ws =>
      have hh := ih ws (by simpa using hl) (gaps_tail B a ws hg)
      cases b <;> simp [chooseSum] <;> omega

/-- Finite crossing proof: the integer distance to the target decreases
at every swap which has not yet crossed it. No assumed path or sorting theorem. -/
theorem cross_fuel (ws : List Int) (B X : Int) (last : List Bool)
    (hp : Packed last) (hlast : last.length=ws.length)
    (hB : 0≤B) (hg : GoodGaps B ws) (hmax : X≤chooseSum ws last)
    (fuel : Nat) :
    ∀ bs : List Bool, bs.length=ws.length → selected bs=selected last →
      chooseSum ws bs≤X → X-chooseSum ws bs≤(fuel:Int) →
      ∃ cs : List Bool, cs.length=ws.length ∧ selected cs=selected last ∧
        X≤chooseSum ws cs ∧ chooseSum ws cs≤X+B := by
  induction fuel with
  | zero =>
    intro bs hl hc hlo hdist
    exact ⟨bs,hl,hc,by omega,by omega⟩
  | succ fuel ih =>
    intro bs hl hc hlo hdist
    by_cases he : chooseSum ws bs=X
    · exact ⟨bs,hl,hc,by omega,by omega⟩
    · rcases advance_or_packed bs with hpack|⟨cs,hs⟩
      · have hsame := packed_unique bs last hpack hp (hl.trans hlast.symm) hc
        rw [hsame] at he hlo
        omega
      · have hv := advance_value hs ws B hl hg
        have hlen := (advance_length hs).symm.trans hl
        have hcount := (advance_selected hs).symm.trans hc
        by_cases hcross : X≤chooseSum ws cs
        · exact ⟨cs,hlen,hcount,hcross,by omega⟩
        · exact ih cs hlen hcount (by omega) (by omega)

/-- Exact fixed-cardinality crossing in an increasing list of integer weights.
The last bitword is the packed suffix; the initial word can be arbitrary. -/
theorem fixed_cardinality_crossing (ws : List Int) (B X : Int) (first last : List Bool)
    (hlf : first.length=ws.length) (hll : last.length=ws.length)
    (hc : selected first=selected last) (hp : Packed last)
    (hB : 0≤B) (hg : GoodGaps B ws)
    (hlo : chooseSum ws first≤X) (hhi : X≤chooseSum ws last) :
    ∃ cs : List Bool, cs.length=ws.length ∧ selected cs=selected last ∧
      X≤chooseSum ws cs ∧ chooseSum ws cs≤X+B := by
  exact cross_fuel ws B X last hp hll hB hg hhi
    (X-chooseSum ws first).toNat first hlf hc hlo (by omega)

/-- All tails drawn from multiples of M keep a previously fixed residue. -/
theorem chooseSum_multiple (ws : List Int) (bs : List Bool) (M : Int)
    (hw : ∀ w∈ws, ∃ z : Int, w=M*z) :
    ∃ z : Int, chooseSum ws bs=M*z := by
  induction ws generalizing bs with
  | nil => exact ⟨0,by cases bs <;> simp [chooseSum]⟩
  | cons a ws ih =>
    cases bs with
    | nil => exact ⟨0,by simp [chooseSum]⟩
    | cons b bs =>
      obtain ⟨v,hv⟩ := hw a (by simp)
      obtain ⟨z,hz⟩ := ih bs (fun w hw' => hw w (by simp [hw']))
      cases b
      · exact ⟨z,by simpa [chooseSum] using hz⟩
      · refine ⟨v+z,?_⟩
        simp [chooseSum,hv,hz,Int.mul_add]

/-- A concrete fixed-size tail crossing preserving the reserved residue.
The only geometric input is the actual sorted list and its endpoint bracket. -/
theorem fixed_cardinality_residue_crossing (ws : List Int) (B X A M r : Int)
    (first last : List Bool)
    (hlf : first.length=ws.length) (hll : last.length=ws.length)
    (hc : selected first=selected last) (hp : Packed last)
    (hB : 0≤B) (hg : GoodGaps B ws)
    (hlo : A+chooseSum ws first≤X) (hhi : X≤A+chooseSum ws last)
    (hw : ∀ w∈ws, ∃ z : Int, w=M*z) (hr : ∃ z : Int, A-r=M*z) :
    ∃ cs : List Bool, cs.length=ws.length ∧ selected cs=selected last ∧
      X≤A+chooseSum ws cs ∧ A+chooseSum ws cs≤X+B ∧
      ∃ z : Int, A+chooseSum ws cs-r=M*z := by
  obtain ⟨cs,hl,hc',h1,h2⟩ := fixed_cardinality_crossing ws B (X-A)
    first last hlf hll hc hp hB hg (by omega) (by omega)
  obtain ⟨u,hu⟩ := chooseSum_multiple ws cs M hw
  obtain ⟨v,hv⟩ := hr
  refine ⟨cs,hl,hc',by omega,by omega,u+v,?_⟩
  rw [Int.mul_add,← hu,← hv]
  omega

theorem swap_fixture :
    chooseSum [2,5,9,12] [true,false,true,false]=11 ∧
      chooseSum [2,5,9,12] [true,false,false,true]=14 := by decide

/-- Without a bounded adjacent gap, fixed-cardinality crossing can miss a target band. -/
theorem unbounded_gap_falsifier :
    ¬ ∃ cs : List Bool, cs.length=2 ∧ selected cs=1 ∧
      (3:Int)≤chooseSum [1,100] cs ∧ chooseSum [1,100] cs≤4 := by
  rintro ⟨cs,hl,hc,hlo,hhi⟩
  cases cs with
  | nil => simp at hl
  | cons a cs =>
    cases cs with
    | nil => simp at hl
    | cons b cs =>
      have hz : cs=[] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hl
        omega
      subst cs
      cases a <;> cases b <;> simp [selected,chooseSum] at hc hlo hhi

#print axioms packed_canonical
#print axioms packed_unique
#print axioms advance_or_packed
#print axioms advance_length
#print axioms advance_selected
#print axioms advance_value
#print axioms cross_fuel
#print axioms fixed_cardinality_crossing
#print axioms chooseSum_multiple
#print axioms fixed_cardinality_residue_crossing
#print axioms swap_fixture
#print axioms unbounded_gap_falsifier

end Erdos845Critical.Swap
