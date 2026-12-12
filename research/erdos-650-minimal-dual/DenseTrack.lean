import MinimalDual
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

set_option warningAsError true

namespace Erdos650.MinimalDual.DenseTrack

open Finset

/-- First strict multiple, valid even when the left endpoint is aligned. -/
def firstMark (k a : Nat) : Nat := k-k%a+a

theorem firstMark_spec {k a : Nat} (ha : 0<a) :
    k < firstMark k a ∧ firstMark k a ≤ k+a ∧ a ∣ firstMark k a := by
  have hm := Nat.mod_lt k ha
  have hle := Nat.mod_le k a
  have he := Nat.mod_add_div k a
  have hb : k-k%a=a*(k/a) := by omega
  refine ⟨by unfold firstMark; omega, by unfold firstMark; omega, ?_⟩
  unfold firstMark
  rw [hb]
  exact Nat.dvd_add ⟨k/a,rfl⟩ (Nat.dvd_refl a)

theorem initial_run {k N a i : Nat} (ha : 0<a) (hi : (i+1)*a<3*N) :
    firstMark k a+i*a ∈ marks k N a := by
  obtain ⟨hl,hu,hd⟩ := firstMark_spec (k:=k) ha
  have he : (i+1)*a=i*a+a := by rw [Nat.add_mul,Nat.one_mul]
  exact mem_marks.mpr ⟨by omega,by omega,Nat.dvd_add hd (Nat.dvd_mul_left a i)⟩

theorem run_card {k N a L : Nat} (ha : 0<a) (hL : L*a<3*N) :
    L ≤ (marks k N a).card := by
  have h := Finset.card_le_card_of_injOn (s:=range L) (t:=marks k N a)
    (fun i => firstMark k a+i*a) (by
      intro i hi
      have hle := Nat.mul_le_mul_right a (show i+1≤L by
        have hh := mem_range.mp hi
        omega)
      exact initial_run ha (by omega))
    (by
      intro i _ j _ h
      change firstMark k a+i*a=firstMark k a+j*a at h
      exact Nat.eq_of_mul_eq_mul_right ha (by omega : i*a=j*a))
  simpa only [card_range] using h

/-- The holes are actual union marks outside the chosen dominant row.
This definition retains the common integer endpoint. -/
def holes (k N : Nat) (S : Finset Nat) (a : Nat) : Finset Nat :=
  Nbr (marks k N) S \ marks k N a

theorem holes_card_add {k N a : Nat} {S : Finset Nat} (ha : a∈S) :
    (holes k N S a).card+(marks k N a).card=(Nbr (marks k N) S).card :=
  Finset.card_sdiff_add_card_eq_card (row_subset ha)

theorem hole_of_nondivisible {k N a b z : Nat} {S : Finset Nat}
    (hb : b∈S) (hz : z∈marks k N b) (h : ¬a∣z) : z∈holes k N S a := by
  apply mem_sdiff.mpr
  exact ⟨row_subset hb hz,fun hm => h (mem_marks.mp hm).2.2⟩

/-- A pair of adjacent a-multiples in a b-triple forces a | 2b. -/
theorem adjacent_divides_double {a b x : Nat} (hx : a∣x) (hy : a∣x+b) :
    a∣2*b := by
  have hd := Nat.dvd_sub hy hx
  rw [show x+b-x=b by omega] at hd
  exact Nat.dvd_trans hd (Nat.dvd_mul_left b 2)

/-- In any three consecutive multiples of a bad stride there are two
holes. Keep the actual ordered positions, not just their number. -/
theorem bad_triple_holes {k N a b x : Nat} {S : Finset Nat}
    (hb : b∈S) (hb0 : 0<b) (hbad : ¬a∣2*b)
    (h0 : x∈marks k N b) (h1 : x+b∈marks k N b) (h2 : x+2*b∈marks k N b) :
    ∃ u∈holes k N S a, ∃ v∈holes k N S a,
      x≤u ∧ u<v ∧ v≤x+2*b ∧ (v-u=b ∨ v-u=2*b) := by
  by_cases hx : a∣x
  · have hn1 : ¬a∣x+b := fun h => hbad (adjacent_divides_double hx h)
    have hn2 : ¬a∣x+2*b := by
      intro h
      have hd := Nat.dvd_sub h hx
      rw [show x+2*b-x=2*b by omega] at hd
      exact hbad hd
    exact ⟨x+b,hole_of_nondivisible hb h1 hn1,x+2*b,
      hole_of_nondivisible hb h2 hn2,by omega,by omega,le_rfl,Or.inl (by omega)⟩
  · by_cases hy : a∣x+b
    · have hn2 : ¬a∣x+2*b := by
        intro h
        have hh : a∣(x+b)+b := by
          rw [show (x+b)+b=x+2*b by omega]
          exact h
        exact hbad (adjacent_divides_double hy hh)
      exact ⟨x,hole_of_nondivisible hb h0 hx,x+2*b,
        hole_of_nondivisible hb h2 hn2,le_rfl,by omega,le_rfl,Or.inr (by omega)⟩
    · exact ⟨x,hole_of_nondivisible hb h0 hx,x+b,
        hole_of_nondivisible hb h1 hy,le_rfl,by omega,by omega,Or.inl (by omega)⟩

theorem first_triple {k N b : Nat} (hb : 0<b) (hlt : b<N) :
    firstMark k b∈marks k N b ∧ firstMark k b+b∈marks k N b ∧
      firstMark k b+2*b∈marks k N b := by
  have h0 := initial_run (k:=k) (N:=N) (i:=0) hb (by omega)
  have h1 := initial_run (k:=k) (N:=N) (i:=1) hb (by omega)
  have h2 := initial_run (k:=k) (N:=N) (i:=2) hb (by omega)
  exact ⟨by simpa using h0,by simpa using h1,h2⟩

/-- A bad stride smaller than N/2 would contain two disjoint triples,
forcing four distinct actual holes. The bound of three is essential. -/
theorem bad_half_stride {k N a b : Nat} {S : Finset Nat}
    (hb : b∈S) (hb0 : 0<b) (hbad : ¬a∣2*b)
    (hH : (holes k N S a).card≤3) : N≤2*b := by
  by_contra! hsmall
  let x := firstMark k b
  have h0 : x∈marks k N b := by
    simpa [x] using (initial_run (k:=k) (N:=N) (i:=0) hb0 (by omega))
  have h1 : x+b∈marks k N b := by
    simpa [x] using (initial_run (k:=k) (N:=N) (i:=1) hb0 (by omega))
  have h2 : x+2*b∈marks k N b := initial_run (i:=2) hb0 (by omega)
  have h3 : x+3*b∈marks k N b := initial_run (i:=3) hb0 (by omega)
  have h4 : (x+3*b)+b∈marks k N b := by
    rw [show (x+3*b)+b=x+4*b by omega]
    exact initial_run (i:=4) hb0 (by omega)
  have h5 : (x+3*b)+2*b∈marks k N b := by
    rw [show (x+3*b)+2*b=x+5*b by omega]
    exact initial_run (i:=5) hb0 (by omega)
  obtain ⟨u,hu,v,hv,hxu,huv,hvx,_⟩ := bad_triple_holes hb hb0 hbad h0 h1 h2
  obtain ⟨w,hw,z,hz,hwx,hwz,hzx,_⟩ := bad_triple_holes hb hb0 hbad h3 h4 h5
  let X : Finset Nat := {u,v}
  let Y : Finset Nat := {w,z}
  have hd : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    simp only [X,mem_insert,mem_singleton] at ht
    simp only [Y,mem_insert,mem_singleton] at ht'
    rcases ht with h|h <;> rcases ht' with h'|h' <;> omega
  have hsub : X∪Y⊆holes k N S a := by
    intro t ht
    simp only [mem_union,X,Y,mem_insert,mem_singleton] at ht
    rcases ht with (rfl|rfl)|(rfl|rfl)
    · exact hu
    · exact hv
    · exact hw
    · exact hz
  have hc := card_le_card hsub
  have hX : X.card=2 := Finset.card_pair (by omega : u≠v)
  have hY : Y.card=2 := Finset.card_pair (by omega : w≠z)
  rw [Finset.card_union_of_disjoint hd,hX,hY] at hc
  omega

/-- Above N/2 a hole gap encodes at most one stride strictly below N.
The aligned stride N is kept separately. -/
theorem gap_code_injective {N b c d : Nat}
    (hb : b<N) (hc : c<N) (hbh : N≤2*b) (hch : N≤2*c)
    (hd : d=b ∨ d=2*b) (he : d=c ∨ d=2*c) : b=c := by
  rcases hd with h|h <;> rcases he with h'|h' <;> omega

def goodStrides (S : Finset Nat) (a : Nat) : Finset Nat :=
  S.filter fun b => a∣2*b

def badStrides (S : Finset Nat) (N a : Nat) : Finset Nat :=
  S.filter fun b => ¬a∣2*b ∧ b≠N

def holePairs (H : Finset Nat) : Finset (Nat × Nat) :=
  (H ×ˢ H).filter fun p => p.1<p.2

/-- Actual bad strides inject into unordered pairs of actual holes.
This uses the strict interval length to obtain the three-hit witness. -/
theorem bad_card_le {k N a : Nat} {S : Finset Nat}
    (hstride : ∀ b∈S,0<b ∧ b≤N)
    (hH : (holes k N S a).card≤3) :
    (badStrides S N a).card≤(holes k N S a).card.choose 2 := by
  classical
  let T := badStrides S N a
  let Q := holePairs (holes k N S a)
  have hw : ∀ b∈T, ∃ p : Nat×Nat, p∈Q ∧ (p.2-p.1=b ∨ p.2-p.1=2*b) := by
    intro b hb
    have he := mem_filter.mp hb
    have hpos := (hstride b he.1).1
    have hlt : b<N := by have := (hstride b he.1).2; omega
    have h := first_triple (k:=k) hpos hlt
    obtain ⟨u,hu,v,hv,_,huv,_,hg⟩ :=
      bad_triple_holes he.1 hpos he.2.1 h.1 h.2.1 h.2.2
    exact ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,huv⟩,hg⟩
  let f : Nat → Nat×Nat := fun b =>
    if h : b∈T then Classical.choose (hw b h) else (0,0)
  have hf : ∀ b∈T, f b∈Q ∧ ((f b).2-(f b).1=b ∨ (f b).2-(f b).1=2*b) := by
    intro b hb
    simpa [f,hb] using Classical.choose_spec (hw b hb)
  have hi : Set.InjOn f (↑T : Set Nat) := by
    intro b hb c hc he
    have hb' := mem_filter.mp (show b∈T from hb)
    have hc' := mem_filter.mp (show c∈T from hc)
    have hbN : b<N := by have := (hstride b hb'.1).2; have := hb'.2.2; omega
    have hcN : c<N := by have := (hstride c hc'.1).2; have := hc'.2.2; omega
    have hbh := bad_half_stride hb'.1 (hstride b hb'.1).1 hb'.2.1 hH
    have hch := bad_half_stride hc'.1 (hstride c hc'.1).1 hc'.2.1 hH
    have hfb := (hf b hb).2
    have hfc := (hf c hc).2
    rw [he] at hfb
    exact gap_code_injective hbN hcN hbh hch hfb hfc
  have hcard := card_le_card_of_injOn f (fun b hb => (hf b hb).1) hi
  have hQ : Q.card=(holes k N S a).card.choose 2 := by
    unfold Q holePairs
    exact Finset.card_product_filter_lt
  rw [hQ] at hcard
  exact hcard

/-- The ordinary tracks occupy a one-dimensional integer grid:
each b is encoded by the positive integer 2b/a. -/
theorem good_card_le {N a K : Nat} {S : Finset Nat}
    (ha : 0<a) (hstride : ∀ b∈S,0<b ∧ b≤N)
    (hscale : 2*N<(K+1)*a) :
    (goodStrides S a).card≤K := by
  have h := card_le_card_of_injOn (s:=goodStrides S a) (t:=Icc 1 K)
    (fun b => (2*b)/a) (by
      intro b hb
      obtain ⟨hs,hd⟩ := mem_filter.mp hb
      obtain ⟨hpos,hbN⟩ := hstride b hs
      have he := Nat.div_mul_cancel hd
      have hp : 0<2*b/a := by
        by_contra! hz
        have hzero : 2*b/a=0 := by omega
        rw [hzero,Nat.zero_mul] at he
        omega
      have hq : 2*b/a≤K := by
        by_contra! hlt
        have hmul := Nat.mul_le_mul_right a (show K+1≤2*b/a by omega)
        rw [he] at hmul
        omega
      exact mem_Icc.mpr ⟨by omega,hq⟩)
    (by
      intro b hb c hc he
      have hb' := (mem_filter.mp (show b∈goodStrides S a from hb)).2
      have hc' := (mem_filter.mp (show c∈goodStrides S a from hc)).2
      have h1 := Nat.div_mul_cancel hb'
      have h2 := Nat.div_mul_cancel hc'
      change 2*b/a=2*c/a at he
      rw [he] at h1
      omega)
  simpa using h

/-- New dense-track capacity: ordinary grid + actual hole pairs +
at most one strict-endpoint exceptional stride. -/
theorem dense_track_capacity {k N a K : Nat} {S : Finset Nat}
    (ha : 0<a) (hstride : ∀ b∈S,0<b ∧ b≤N)
    (hH : (holes k N S a).card≤3) (hscale : 2*N<(K+1)*a) :
    S.card≤K+(holes k N S a).card.choose 2+1 := by
  have hg := good_card_le ha hstride hscale
  have hb := bad_card_le hstride hH
  have hsub : S⊆goodStrides S a ∪ badStrides S N a ∪ {N} := by
    intro b hs
    by_cases he : a∣2*b
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hs,he⟩))))
    · by_cases hn : b=N
      · exact mem_union.mpr (Or.inr (mem_singleton.mpr hn))
      · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hs,he,hn⟩))))
  have hc := card_le_card hsub
  have h1 := card_union_le (goodStrides S a) (badStrides S N a)
  have h2 := card_union_le (goodStrides S a ∪ badStrides S N a) ({N}:Finset Nat)
  rw [card_singleton] at h2
  omega

theorem stride_height_bound {k N a : Nat} {S : Finset Nat}
    (ha : a∈S) (ha0 : 0<a) (hg : (Nbr (marks k N) S).card≤12) :
    3*N≤13*a := by
  by_contra! hh
  have hc := run_card (k:=k) (L:=13) ha0 hh
  have hsub := card_le_card (row_subset (k:=k) (N:=N) ha)
  omega

/-- Actual thirteen-label / twelve-mark obstruction cannot contain
a stride whose row has nine or more points. No Hall premise is needed. -/
theorem no_dense_thirteen {k N a : Nat} {S : Finset Nat}
    (hstride : ∀ b∈S,0<b ∧ b≤N) (ha : a∈S)
    (hg : (Nbr (marks k N) S).card≤12) (hS : 13≤S.card) :
    (marks k N a).card≤8 := by
  by_contra! hlarge
  have hcard := holes_card_add (k:=k) (N:=N) ha
  have hH : (holes k N S a).card≤3 := by omega
  have ha0 := (hstride a ha).1
  have hheight := stride_height_bound ha ha0 hg
  have hscale : 2*N<(8+1)*a := by omega
  have hc := dense_track_capacity ha0 hstride hH hscale
  have hchoose := Nat.choose_le_choose 2 hH
  have hv : (3:Nat).choose 2=3 := by decide
  omega

/-- Same actual minimal Hall circuit, strict open endpoints.
Every stride has at most eight hits and satisfies N ≤ 3a. -/
theorem circuit_thirteen_stride {k N a : Nat} {S : Finset Nat}
    (h : Circuit (marks k N) S) (hS : S.card=13)
    (hstride : ∀ b∈S,0<b ∧ b≤N) (ha : a∈S) :
    (marks k N a).card≤8 ∧ N≤3*a := by
  have hcard := card_exact h
  have hg : (Nbr (marks k N) S).card≤12 := by omega
  have hc := no_dense_thirteen hstride ha hg (by omega)
  refine ⟨hc,?_⟩
  by_contra! hh
  have hr := run_card (k:=k) (N:=N) (L:=9) (hstride a ha).1 (by omega)
  omega

/-- Deleting the half-stride condition gives two encodings of one gap. -/
theorem half_gate_falsifier :
    (4=2 ∨ 4=2*2) ∧ (4=4 ∨ 4=2*4) ∧ (2:Nat)≠4 := by decide

/-- Strict endpoint N can have only two marks. -/
theorem endpoint_control : marks 0 4 4 = ({4,8}:Finset Nat) := by decide

/-- Four holes really can pay two disjoint bad triples, unlike three. -/
theorem four_hole_control :
    ¬ (3:Nat)∣(2*2) ∧
    (({2,4,8,10}:Finset Nat).card=4) ∧
    (∀ z∈({2,4,8,10}:Finset Nat), ¬ (3:Nat)∣z) := by decide

#print axioms firstMark_spec
#print axioms initial_run
#print axioms run_card
#print axioms holes_card_add
#print axioms hole_of_nondivisible
#print axioms adjacent_divides_double
#print axioms bad_triple_holes
#print axioms first_triple
#print axioms bad_half_stride
#print axioms gap_code_injective
#print axioms bad_card_le
#print axioms good_card_le
#print axioms dense_track_capacity
#print axioms stride_height_bound
#print axioms no_dense_thirteen
#print axioms circuit_thirteen_stride
#print axioms half_gate_falsifier
#print axioms endpoint_control
#print axioms four_hole_control

end Erdos650.MinimalDual.DenseTrack
