import MinimalDual
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.GCDMonoid.Finset

set_option warningAsError true
namespace Erdos650.OverlapRatio
open Finset Erdos650.MinimalDual

/-- An edge records two different common marks in the original open
integer window, not merely intersection of abstract neighborhoods. -/
def DoubleOverlap (k N a b : Nat) : Prop :=
  ∃ u v, u<v ∧ u∈marks k N a ∧ v∈marks k N a ∧
    u∈marks k N b ∧ v∈marks k N b

/-- The graph edge forces short rational commensurability, with the
bound measured in the actual common Hall neighborhood. -/
theorem edge_ratio {k N a b : Nat} {S : Finset Nat}
    (ha : a∈S) (hb : b∈S) (ha0 : 0<a) (hb0 : 0<b)
    (h : DoubleOverlap k N a b) :
    ∃ i j : Nat, 0<i ∧ 0<j ∧
      i+1≤(Nbr (marks k N) S).card ∧ j+1≤(Nbr (marks k N) S).card ∧
      a*i=b*j := by
  obtain ⟨u,v,huv,hua,hva,hub,hvb⟩ := h
  obtain ⟨i,hi,hic⟩ := span_card ha0 hua hva (by omega)
  obtain ⟨j,hj,hjc⟩ := span_card hb0 hub hvb (by omega)
  have hia := card_le_card (row_subset (k:=k) (N:=N) ha)
  have hjb := card_le_card (row_subset (k:=k) (N:=N) hb)
  have hip : 0<i := by
    by_contra hh
    have he : i=0 := by omega
    simp [he] at hi
    omega
  have hjp : 0<j := by
    by_contra hh
    have he : j=0 := by omega
    simp [he] at hj
    omega
  refine ⟨i,j,hip,hjp,hic.trans hia,hjc.trans hjb,?_⟩
  rw [Nat.mul_comm a i,Nat.mul_comm b j]
  omega

theorem edge_lcm {k N a b : Nat} (h : DoubleOverlap k N a b) :
    a.lcm b + 2 ≤ 3*N := by
  obtain ⟨u,v,huv,hua,hva,hub,hvb⟩ := h
  obtain ⟨hul,_,hud⟩ := mem_marks.mp hua
  obtain ⟨_,hvh,hvd⟩ := mem_marks.mp hva
  have hd := Nat.lcm_dvd (Nat.dvd_sub hvd hud)
    (Nat.dvd_sub (mem_marks.mp hvb).2.2 (mem_marks.mp hub).2.2)
  have hle := Nat.le_of_dvd (show 0<v-u by omega) hd
  omega

def bound (k N : Nat) (S : Finset Nat) : Nat := (Nbr (marks k N) S).card-1

/-- Fixed-length paths in the graph of double intersections. The
definition retains the ORIGINAL finite row set at every step. -/
inductive RatioPath (k N : Nat) (S : Finset Nat) : Nat → Nat → Nat → Prop
  | nil {a} : a∈S → 0<a → RatioPath k N S a a 0
  | cons {a b c l} : a∈S → 0<a → DoubleOverlap k N a b →
      RatioPath k N S b c l → RatioPath k N S a c (l+1)

theorem path_start {k N a c l : Nat} {S : Finset Nat}
    (h : RatioPath k N S a c l) : a∈S ∧ 0<a := by
  cases h with
  | nil ha hp => exact ⟨ha,hp⟩
  | cons ha hp _ _ => exact ⟨ha,hp⟩

/-- Any path gives a ratio with numerator and denominator at most B^l.
No statement of connectedness of the whole row graph is assumed. -/
theorem path_ratio {k N a c l : Nat} {S : Finset Nat}
    (h : RatioPath k N S a c l) :
    ∃ i j : Nat, 0<i ∧ 0<j ∧ i≤(bound k N S)^l ∧
      j≤(bound k N S)^l ∧ a*i=c*j := by
  induction h with
  | nil _ _ => exact ⟨1,1,by decide,by decide,by simp,by simp,rfl⟩
  | @cons a b c l ha ha0 hedge hpath ih =>
    obtain ⟨hb,hb0⟩ := path_start hpath
    obtain ⟨x,y,hx,hy,hxb,hyb,he⟩ := edge_ratio ha hb ha0 hb0 hedge
    obtain ⟨i,j,hi,hj,hib,hjb,he'⟩ := ih
    have hxB : x≤bound k N S := by unfold bound; omega
    have hyB : y≤bound k N S := by unfold bound; omega
    refine ⟨x*i,y*j,Nat.mul_pos hx hi,Nat.mul_pos hy hj,?_,?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_comm x i]
      exact Nat.mul_le_mul hib hxB
    · rw [Nat.pow_succ,Nat.mul_comm y j]
      exact Nat.mul_le_mul hjb hyB
    · calc
        a*(x*i) = (a*x)*i := by ac_rfl
        _ = (b*y)*i := by rw [he]
        _ = (b*i)*y := by ac_rfl
        _ = (c*j)*y := by rw [he']
        _ = c*(y*j) := by ac_rfl

/-- Stronger arithmetic than a magnitude bound: edge multipliers
divide B!, so path multipliers divide (B!)^l. -/
theorem path_factorial_ratio {k N a c l : Nat} {S : Finset Nat}
    (h : RatioPath k N S a c l) :
    ∃ i j : Nat, 0<i ∧ 0<j ∧ i∣(bound k N S).factorial^l ∧
      j∣(bound k N S).factorial^l ∧ a*i=c*j := by
  induction h with
  | nil _ _ => exact ⟨1,1,by decide,by decide,by simp,by simp,rfl⟩
  | @cons a b c l ha ha0 hedge hpath ih =>
    obtain ⟨hb,hb0⟩ := path_start hpath
    obtain ⟨x,y,hx,hy,hxb,hyb,he⟩ := edge_ratio ha hb ha0 hb0 hedge
    obtain ⟨i,j,hi,hj,hib,hjb,he'⟩ := ih
    have hxB : x≤bound k N S := by unfold bound; omega
    have hyB : y≤bound k N S := by unfold bound; omega
    refine ⟨x*i,y*j,Nat.mul_pos hx hi,Nat.mul_pos hy hj,?_,?_,?_⟩
    · rw [Nat.pow_succ,Nat.mul_comm x i]
      exact Nat.mul_dvd_mul hib (Nat.dvd_factorial hx hxB)
    · rw [Nat.pow_succ,Nat.mul_comm y j]
      exact Nat.mul_dvd_mul hjb (Nat.dvd_factorial hy hyB)
    · calc
        a*(x*i) = (a*x)*i := by ac_rfl
        _ = (b*y)*i := by rw [he]
        _ = (b*i)*y := by ac_rfl
        _ = (c*j)*y := by rw [he']
        _ = c*(y*j) := by ac_rfl

/-- All primes above B have equal valuations throughout each connected
component: expressed as equality of every prime-power divisibility test. -/
theorem path_large_prime_power {k N a c l p e : Nat} {S : Finset Nat}
    (h : RatioPath k N S a c l) (hp : Nat.Prime p) (hbig : bound k N S<p) :
    p^e∣a ↔ p^e∣c := by
  obtain ⟨i,j,_,_,hi,hj,he⟩ := path_factorial_ratio h
  have hcop : p.Coprime (bound k N S).factorial :=
    hp.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hbig) (hp.dvd_factorial.mp hd))
  have hcp := (hcop.pow_left e).pow_right l
  have hci : (p^e).Coprime i := hcp.coprime_dvd_right hi
  have hcj : (p^e).Coprime j := hcp.coprime_dvd_right hj
  constructor
  · intro hd
    have hd' : p^e∣a*i := dvd_mul_of_dvd_left hd _
    rw [he] at hd'
    exact hcj.dvd_of_dvd_mul_right hd'
  · intro hd
    have hd' : p^e∣c*j := dvd_mul_of_dvd_left hd _
    rw [←he] at hd'
    exact hci.dvd_of_dvd_mul_right hd'

/-- For a minimal s-row obstruction, the edge multiplier bound is s-2. -/
theorem circuit_edge_ratio {k N a b : Nat} {S : Finset Nat}
    (hc : Circuit (marks k N) S) (ha : a∈S) (hb : b∈S)
    (ha0 : 0<a) (hb0 : 0<b) (h : DoubleOverlap k N a b) :
    ∃ i j : Nat, 0<i ∧ 0<j ∧ i+2≤S.card ∧ j+2≤S.card ∧ a*i=b*j := by
  obtain ⟨i,j,hi,hj,hic,hjc,he⟩ := edge_ratio ha hb ha0 hb0 h
  have hg := card_exact hc
  exact ⟨i,j,hi,hj,by omega,by omega,he⟩

/-- A single common mark does NOT force bounded rational ratios. -/
theorem single_overlap_control :
    143∈marks 130 13 11 ∧ 143∈marks 130 13 13 ∧
    (Nbr (marks 130 13) ({11,13}:Finset Nat)).card=5 ∧
    ¬ ∃ i j : Nat, 0<i ∧ 0<j ∧ i≤4 ∧ j≤4 ∧ 11*i=13*j := by
  refine ⟨by decide,by decide,by decide,?_⟩
  rintro ⟨i,j,hi,hj,hib,hjb,he⟩
  omega

#print axioms edge_ratio
#print axioms edge_lcm
#print axioms path_ratio
#print axioms path_factorial_ratio
#print axioms path_large_prime_power
#print axioms circuit_edge_ratio
#print axioms single_overlap_control
/-- For a component C, the shared gcd absorbs the common scale.
If every member lies within L double-overlap edges of a, the reduced
stride a/gcd(C) divides the single finite integer (B!)^L. -/
theorem component_divisor_lattice {k N a L : Nat} {S C : Finset Nat}
    (ha : a∈C) (ha0 : 0<a)
    (hpaths : ∀ c∈C, ∃ l≤L, RatioPath k N S a c l) :
    a / C.gcd (fun c : Nat => c) ∣ (bound k N S).factorial^L := by
  let F := (bound k N S).factorial^L
  have hall : ∀ c∈C, a∣c*F := by
    intro c hc
    obtain ⟨l,hl,hpath⟩ := hpaths c hc
    obtain ⟨i,j,_,_,_,hj,he⟩ := path_factorial_ratio hpath
    have hjF : j∣F := hj.trans (Nat.pow_dvd_pow _ hl)
    have had : a∣c*j := by rw [←he]; exact Nat.dvd_mul_right _ _
    exact had.trans (Nat.mul_dvd_mul (dvd_refl c) hjF)
  have hgcd : a∣C.gcd (fun c => c*F) := Finset.dvd_gcd hall
  have hg : a∣C.gcd (fun c : Nat => c) * F := by
    rw [Finset.gcd_mul_right] at hgcd
    simpa using hgcd
  have hda : C.gcd (fun c : Nat => c)∣a := Finset.gcd_dvd ha
  have hpos : 0<C.gcd (fun c : Nat => c) := by
    by_contra hh
    have he : C.gcd (fun c : Nat => c)=0 := by omega
    rw [he] at hda
    have hzero : a=0 := by simpa using hda
    omega
  obtain ⟨t,ht⟩ := hg
  have hm : (a/C.gcd (fun c : Nat => c))*C.gcd (fun c : Nat => c)=a := Nat.div_mul_cancel hda
  refine ⟨t,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc
    C.gcd (fun c : Nat => c) * F = a*t := ht
    _ = ((a/C.gcd (fun c : Nat => c))*C.gcd (fun c : Nat => c))*t := by rw [hm]
    _ = C.gcd (fun c : Nat => c)*((a/C.gcd (fun c : Nat => c))*t) := by ac_rfl

#print axioms component_divisor_lattice

end Erdos650.OverlapRatio
