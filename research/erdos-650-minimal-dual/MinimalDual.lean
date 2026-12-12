import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

set_option warningAsError true
namespace Erdos650.MinimalDual
open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def Nbr (t : α → Finset β) (S : Finset α) := S.biUnion t

def Circuit (t : α → Finset β) (S : Finset α) : Prop :=
  (Nbr t S).card < S.card ∧
    ∀ T : Finset α, T ⊂ S → T.card ≤ (Nbr t T).card

omit [DecidableEq α] in
theorem minimal_exists (t : α → Finset β) (S : Finset α)
    (h : (Nbr t S).card < S.card) :
    ∃ T ⊆ S, Circuit t T := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases hh : ∀ T : Finset α, T ⊂ S → T.card ≤ (Nbr t T).card
    · exact ⟨S,subset_rfl,h,hh⟩
    · have hex : ∃ T : Finset α, T ⊂ S ∧ (Nbr t T).card < T.card := by
        by_contra hn
        apply hh
        intro T ht
        by_contra hbad
        exact hn ⟨T,ht,by omega⟩
      obtain ⟨T,hT,hdef⟩ := hex
      obtain ⟨V,hV,hc⟩ := ih T hT hdef
      exact ⟨V,hV.trans hT.le,hc⟩

theorem card_exact {t : α → Finset β} {S : Finset α}
    (h : Circuit t S) : (Nbr t S).card+1=S.card := by
  obtain ⟨a,ha⟩ := card_pos.mp (by have := h.1; omega : 0<S.card)
  have h1 := h.2 (S.erase a) (erase_ssubset ha)
  have h2 := card_le_card (biUnion_subset_biUnion_of_subset_left t (erase_subset a S))
  rw [card_erase_of_mem ha] at h1
  have hdef := h.1
  unfold Nbr at hdef h1 ⊢
  omega

def touches (t : α → Finset β) (S : Finset α) (U : Finset β) : Finset α :=
  S.filter fun a => (t a ∩ U).Nonempty

omit [DecidableEq α] in
theorem mem_touches {t : α → Finset β} {S : Finset α} {U : Finset β} {a : α} :
    a ∈ touches t S U ↔ a ∈ S ∧ ∃ b ∈ U, b ∈ t a := by
  simp only [touches,mem_filter,Finset.Nonempty,mem_inter]
  constructor
  · rintro ⟨ha,b,hb,hu⟩
    exact ⟨ha,b,hu,hb⟩
  · rintro ⟨ha,b,hu,hb⟩
    exact ⟨ha,b,hb,hu⟩

/-- Every nonempty set on the mark side of a minimal Hall obstruction
has strictly more adjacent strides. This is a same-subset constraint. -/
theorem dual_expansion {t : α → Finset β} {S : Finset α}
    (h : Circuit t S) {U : Finset β} (hU : U ⊆ Nbr t S) (hne : U.Nonempty) :
    U.card+1 ≤ (touches t S U).card := by
  let B := touches t S U
  let T := S \ B
  have hBS : B ⊆ S := filter_subset _ _
  obtain ⟨b,hb⟩ := hne
  obtain ⟨a,ha,hab⟩ := mem_biUnion.mp (hU hb)
  have haB : a ∈ B := mem_touches.mpr ⟨ha,b,hb,hab⟩
  have hT : T ⊂ S := (ssubset_iff_of_subset sdiff_subset).mpr
    ⟨a,ha,fun hh => (mem_sdiff.mp hh).2 haB⟩
  have hsub : Nbr t T ⊆ Nbr t S \ U := by
    intro v hv
    obtain ⟨x,hx,hxv⟩ := mem_biUnion.mp hv
    obtain ⟨hxS,hxB⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hxS,hxv⟩,?_⟩
    intro hvU
    exact hxB (mem_touches.mpr ⟨hxS,v,hvU,hxv⟩)
  have hc := (h.2 T hT).trans (card_le_card hsub)
  have hcard := card_exact h
  have huc := card_le_card hU
  have hbc := card_le_card hBS
  change (S \ B).card ≤ (Nbr t S \ U).card at hc
  rw [card_sdiff_of_subset hBS, card_sdiff_of_subset hU] at hc
  change U.card+1≤B.card
  omega

/-- The dual strict expansion and exact defect recover all proper
primal Hall inequalities. No external matching witness is assumed. -/
theorem circuit_of_dual {t : α → Finset β} {S : Finset α}
    (he : (Nbr t S).card+1=S.card)
    (hd : ∀ U : Finset β, U ⊆ Nbr t S → U.Nonempty →
      U.card+1 ≤ (touches t S U).card) : Circuit t S := by
  refine ⟨by omega,?_⟩
  intro T hT
  have hTS : T ⊆ S := hT.le
  have hN : Nbr t T ⊆ Nbr t S := biUnion_subset_biUnion_of_subset_left _ hTS
  let U := Nbr t S \ Nbr t T
  have huc : U.card = (Nbr t S).card-(Nbr t T).card := card_sdiff_of_subset hN
  by_cases hU : U.Nonempty
  · have hh := hd U sdiff_subset hU
    have hsub : touches t S U ⊆ S \ T := by
      intro a ha
      obtain ⟨haS,b,hbU,hb⟩ := mem_touches.mp ha
      refine mem_sdiff.mpr ⟨haS,?_⟩
      intro haT
      exact (mem_sdiff.mp hbU).2 (mem_biUnion.mpr ⟨a,haT,hb⟩)
    have hb := hh.trans (card_le_card hsub)
    rw [card_sdiff_of_subset hTS,huc] at hb
    have hnc := card_le_card hN
    have htc := card_le_card hTS
    omega
  · have hu : U = ∅ := not_nonempty_iff_eq_empty.mp hU
    rw [hu,card_empty] at huc
    have htc := card_lt_card hT
    have hnc := card_le_card hN
    omega

theorem circuit_iff_dual (t : α → Finset β) (S : Finset α) :
    Circuit t S ↔ (Nbr t S).card+1=S.card ∧
      ∀ U : Finset β, U ⊆ Nbr t S → U.Nonempty →
        U.card+1 ≤ (touches t S U).card := by
  exact ⟨fun h => ⟨card_exact h,fun _ => dual_expansion h⟩,
    fun h => circuit_of_dual h.1 h.2⟩

theorem two_supports {t : α → Finset β} {S : Finset α}
    (h : Circuit t S) {b : β} (hb : b ∈ Nbr t S) :
    ∃ a ∈ S, ∃ a' ∈ S, a ≠ a' ∧ b ∈ t a ∧ b ∈ t a' := by
  have hh := dual_expansion h (U:={b}) (singleton_subset_iff.mpr hb)
    (singleton_nonempty b)
  rw [card_singleton] at hh
  obtain ⟨a,ha,a',ha',hne⟩ := one_lt_card.mp (by omega : 1<(touches t S {b}).card)
  obtain ⟨hs,c,hc,ht⟩ := mem_touches.mp ha
  obtain ⟨hs',c',hc',ht'⟩ := mem_touches.mp ha'
  have h1 : c=b := mem_singleton.mp hc
  have h2 : c'=b := mem_singleton.mp hc'
  exact ⟨a,hs,a',hs',hne,h1 ▸ ht,h2 ▸ ht'⟩

/-- Removing any one stride leaves the full original mark set, not just
a set of equal cardinality. -/
theorem erase_preserves_neighbors {t : α → Finset β} {S : Finset α}
    (h : Circuit t S) {a : α} (ha : a ∈ S) :
    Nbr t (S.erase a)=Nbr t S := by
  have he := card_exact h
  have hh := h.2 (S.erase a) (erase_ssubset ha)
  rw [card_erase_of_mem ha] at hh
  exact eq_of_subset_of_card_le (biUnion_subset_biUnion_of_subset_left _ (erase_subset _ _))
    (by omega)

/-- Exact original integer interval. No normalization of divisibility. -/
def marks (k N a : Nat) : Finset Nat :=
  (Ioo k (k+3*N)).filter fun b => a∣b

theorem mem_marks {k N a b : Nat} :
    b ∈ marks k N a ↔ k<b ∧ b<k+3*N ∧ a∣b := by
  simp [marks,and_assoc]

def left (k N a : Nat) : Nat := k+N-(k+N)%a
def right (k N a : Nat) : Nat := left k N a+a

theorem left_dvd (k N a : Nat) : a∣left k N a := by
  refine ⟨(k+N)/a,?_⟩
  have h := Nat.mod_add_div (k+N) a
  unfold left
  omega

theorem crossing {k N a : Nat} (ha : 0<a) (haN : a≤N) :
    left k N a ∈ marks k N a ∧ right k N a ∈ marks k N a ∧
    left k N a≤k+N ∧ k+N<right k N a ∧ right k N a≤k+2*N := by
  have hm := Nat.mod_lt (k+N) ha
  have hmod := Nat.mod_le (k+N) a
  have hd := left_dvd k N a
  have hr : a∣right k N a := Nat.dvd_add hd (Nat.dvd_refl a)
  rw [mem_marks,mem_marks]
  unfold right at hr ⊢
  unfold left at hd hr ⊢
  omega

/-- The finite index span of any two actual marks of one stride is
at most the number of marks minus one. Intermediate multiples cannot
be deleted from the complete neighborhood. -/
theorem span_card {k N a u v : Nat} (ha : 0<a)
    (hu : u ∈ marks k N a) (hv : v ∈ marks k N a) (huv : u≤v) :
    ∃ j : Nat, v=u+j*a ∧ j+1≤(marks k N a).card := by
  obtain ⟨hul,huh,hud⟩ := mem_marks.mp hu
  obtain ⟨hvl,hvh,hvd⟩ := mem_marks.mp hv
  obtain ⟨j,hj⟩ := Nat.dvd_sub hvd hud
  have he : v=u+j*a := by rw [Nat.mul_comm] at hj; omega
  refine ⟨j,he,?_⟩
  have hh := card_le_card_of_injOn (s:=range (j+1)) (t:=marks k N a)
    (fun i => u+i*a) (by
      intro i hi
      have hi' : i≤j := by have := mem_range.mp hi; omega
      have him := Nat.mul_le_mul_right a hi'
      change u+i*a ∈ marks k N a
      exact mem_marks.mpr ⟨by omega,by omega,
        Nat.dvd_add hud (Nat.dvd_mul_left a i)⟩) (by
      intro i _ l _ h
      change u+i*a=u+l*a at h
      have hh : i*a=l*a := by omega
      exact Nat.eq_of_mul_eq_mul_right ha hh)
  simpa only [card_range] using hh

theorem row_subset {k N a : Nat} {S : Finset Nat} (ha : a ∈ S) :
    marks k N a ⊆ Nbr (marks k N) S := by
  intro b hb
  exact mem_biUnion.mpr ⟨a,ha,hb⟩

/-- Each actual supporting row is visible from its first crossing
pair in a finite signed index range bounded by the SAME union size. -/
theorem bounded_track {k N a b : Nat} {S : Finset Nat}
    (ha : a∈S) (ha0 : 0<a) (haN : a≤N) (hb : b∈marks k N a) :
    ∃ j : Nat, j+1≤(Nbr (marks k N) S).card ∧
      (b=left k N a+j*a ∨ left k N a=b+j*a) := by
  have hl := (crossing (k:=k) ha0 haN).1
  have hc := card_le_card (row_subset (k:=k) (N:=N) ha)
  by_cases h : left k N a≤b
  · obtain ⟨j,he,hj⟩ := span_card ha0 hl hb h
    exact ⟨j,hj.trans hc,Or.inl he⟩
  · obtain ⟨j,he,hj⟩ := span_card ha0 hb hl (by omega)
    exact ⟨j,hj.trans hc,Or.inr he⟩

/-- New finite solver bridge: every mark of a minimal deficient
integer window lies on two DISTINCT selected crossing tracks, with
signed index at most s-2. No unbounded progression search remains. -/
theorem two_bounded_tracks {k N : Nat} {S : Finset Nat}
    (h : Circuit (marks k N) S) (hstride : ∀ a∈S, 0<a ∧ a≤N)
    {b : Nat} (hb : b∈Nbr (marks k N) S) :
    ∃ a∈S, ∃ a'∈S, a≠a' ∧
      ∃ i j : Nat, i+2≤S.card ∧ j+2≤S.card ∧
      (b=left k N a+i*a ∨ left k N a=b+i*a) ∧
      (b=left k N a'+j*a' ∨ left k N a'=b+j*a') := by
  obtain ⟨a,ha,a',ha',hne,hb1,hb2⟩ := two_supports h hb
  obtain ⟨i,hi,hi'⟩ := bounded_track ha (hstride a ha).1 (hstride a ha).2 hb1
  obtain ⟨j,hj,hj'⟩ := bounded_track ha' (hstride a' ha').1 (hstride a' ha').2 hb2
  have he := card_exact h
  exact ⟨a,ha,a',ha',hne,i,j,by omega,by omega,hi',hj'⟩

#print axioms minimal_exists
#print axioms card_exact
#print axioms dual_expansion
#print axioms circuit_iff_dual
#print axioms two_supports
#print axioms erase_preserves_neighbors
#print axioms crossing
#print axioms span_card
#print axioms bounded_track
#print axioms two_bounded_tracks
/-- Actual Hall failure gives a minimal finite obstruction in the
same original divisor set. No choice of an artificial interval is used. -/
theorem matching_or_circuit (k N : Nat) (A : Finset Nat) :
    (∃ f : (↑A : Set Nat) → Nat, Function.Injective f ∧
      ∀ a, k < f a ∧ f a < k+3*N ∧ a.val∣f a) ∨
    (∃ S ⊆ A, Circuit (marks k N) S) := by
  classical
  let t (a : (↑A : Set Nat)) := marks k N a.val
  by_cases hh : ∀ s : Finset (↑A : Set Nat), s.card ≤ (s.biUnion t).card
  · obtain ⟨f,hf,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hh
    exact Or.inl ⟨f,hf,fun a => mem_marks.mp (hmem a)⟩
  · apply Or.inr
    have hex : ∃ s : Finset (↑A : Set Nat), (s.biUnion t).card<s.card := by
      by_contra hn
      apply hh
      intro s
      by_contra hb
      exact hn ⟨s,by omega⟩
    obtain ⟨s,hs⟩ := hex
    let S : Finset Nat := s.image Subtype.val
    have hSA : S ⊆ A := by
      intro a ha
      obtain ⟨b,_,rfl⟩ := mem_image.mp ha
      exact b.property
    have hcard : S.card=s.card := card_image_of_injective _ Subtype.val_injective
    have hN : Nbr (marks k N) S = s.biUnion t := by
      ext b
      constructor
      · intro hb
        obtain ⟨a,ha,hab⟩ := mem_biUnion.mp hb
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        exact mem_biUnion.mpr ⟨x,hx,hab⟩
      · intro hb
        obtain ⟨x,hx,hb⟩ := mem_biUnion.mp hb
        exact mem_biUnion.mpr ⟨x.val,mem_image.mpr ⟨x,hx,rfl⟩,hb⟩
    obtain ⟨V,hV,hc⟩ := minimal_exists (marks k N) S (by rw [hN,hcard]; exact hs)
    exact ⟨V,hV.trans hSA,hc⟩

/-- A checked exclusion of the dual obstruction suffices for the
original strict REAL interval, via the integer floor window. -/
theorem real_matching_of_no_circuit (A : Finset Nat) (N : Nat)
    (x : Real) (hx : 1≤x)
    (hex : ∀ S ⊆ A, ¬Circuit (marks ⌊x⌋₊ N) S) :
    ∃ f : (↑A : Set Nat) → Nat, Function.Injective f ∧
      ∀ a, x<(f a : Real) ∧ (f a : Real)<x+3*(N:Real) ∧ a.val∣f a := by
  let k := ⌊x⌋₊
  rcases matching_or_circuit k N A with ⟨f,hf,h⟩ | ⟨S,hS,hc⟩
  · refine ⟨f,hf,?_⟩
    intro a
    obtain ⟨hl,hu,hd⟩ := h a
    have hx0 : 0≤x := by linarith
    have hk : (k:Real)≤x := Nat.floor_le hx0
    have hlt : x<(k:Real)+1 := Nat.lt_floor_add_one x
    have hlow : ((k+1:Nat):Real)≤(f a:Real) := by exact_mod_cast hl
    have hhigh : (f a:Real)<((k+3*N:Nat):Real) := by exact_mod_cast hu
    push_cast at hlow hhigh
    exact ⟨by linarith,by linarith,hd⟩
  · exact False.elim (hex S hS hc)

#print axioms matching_or_circuit
#print axioms real_matching_of_no_circuit

/-- Finite signed-index relation. For fixed g, it is a finite union
of linear equalities in the coordinates and stride. -/
def OnTrack (u a g b : Nat) : Prop :=
  ∃ j : Nat, j+1≤g ∧ (b=u+j*a ∨ u=b+j*a)

theorem onTrack_iff_actual {k N a b : Nat} {S : Finset Nat}
    (ha : a∈S) (ha0 : 0<a) (haN : a≤N)
    (hb : b∈Nbr (marks k N) S) :
    OnTrack (left k N a) a (Nbr (marks k N) S).card b ↔
      b∈marks k N a := by
  constructor
  · rintro ⟨j,_,h|h⟩
    · obtain ⟨x,_,hxb⟩ := mem_biUnion.mp hb
      obtain ⟨hl,hh,_⟩ := mem_marks.mp hxb
      exact mem_marks.mpr ⟨hl,hh,h ▸ Nat.dvd_add (left_dvd k N a) (Nat.dvd_mul_left a j)⟩
    · obtain ⟨x,_,hxb⟩ := mem_biUnion.mp hb
      obtain ⟨hl,hh,_⟩ := mem_marks.mp hxb
      have hd := left_dvd k N a
      have hj := Nat.dvd_mul_left a j
      have hs := Nat.dvd_sub hd hj
      rw [h, Nat.add_sub_cancel] at hs
      exact mem_marks.mpr ⟨hl,hh,hs⟩
  · intro h
    exact bounded_track ha ha0 haN h

noncomputable def trackTouches (k N : Nat) (S : Finset Nat) (U : Finset Nat) : Finset Nat :=
  open Classical in
  S.filter fun a => ∃ b∈U, OnTrack (left k N a) a (Nbr (marks k N) S).card b

/-- Exact bridge from complete legal divisibility neighborhoods to
bounded linear track incidence, on every mark subset of one endpoint. -/
theorem trackTouches_eq {k N : Nat} {S U : Finset Nat}
    (hs : ∀ a∈S,0<a ∧ a≤N) (hU : U⊆Nbr (marks k N) S) :
    trackTouches k N S U = touches (marks k N) S U := by
  classical
  ext a
  simp only [trackTouches,mem_filter,mem_touches]
  constructor
  · rintro ⟨ha,b,hb,htrack⟩
    exact ⟨ha,b,hb,(onTrack_iff_actual ha (hs a ha).1 (hs a ha).2 (hU hb)).mp htrack⟩
  · rintro ⟨ha,b,hb,hmark⟩
    exact ⟨ha,b,hb,(onTrack_iff_actual ha (hs a ha).1 (hs a ha).2 (hU hb)).mpr hmark⟩

theorem circuit_iff_linear_cuts {k N : Nat} {S : Finset Nat}
    (hs : ∀ a∈S,0<a ∧ a≤N) :
    Circuit (marks k N) S ↔
      (Nbr (marks k N) S).card+1=S.card ∧
      ∀ U : Finset Nat, U⊆Nbr (marks k N) S → U.Nonempty →
        U.card+1≤(trackTouches k N S U).card := by
  rw [circuit_iff_dual]
  constructor
  · rintro ⟨hc,h⟩
    exact ⟨hc,fun U hU hn => by rw [trackTouches_eq hs hU]; exact h U hU hn⟩
  · rintro ⟨hc,h⟩
    exact ⟨hc,fun U hU hn => by rw [←trackTouches_eq hs hU]; exact h U hU hn⟩

#print axioms onTrack_iff_actual
#print axioms trackTouches_eq
#print axioms circuit_iff_linear_cuts

end Erdos650.MinimalDual
