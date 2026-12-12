import DenseTrack

set_option warningAsError true

namespace Erdos650.MinimalDual.DenseTrack.FiveHole
open Finset

/-- A common gap of two distinct short strides is at least half the
window width. This uses the exact new lower stride cutoff 3N/8. -/
theorem common_gap_large {k N a b u v : Nat}
    (ha : 3*N≤8*a) (hb : 3*N≤8*b) (has : 2*a<N) (hbs : 2*b<N)
    (hne : a≠b) (huv : u<v)
    (hua : u∈marks k N a) (hva : v∈marks k N a)
    (hub : u∈marks k N b) (hvb : v∈marks k N b) :
    3*N≤2*(v-u) := by
  by_contra! hgap
  obtain ⟨i,hi⟩ := Nat.dvd_sub (mem_marks.mp hva).2.2 (mem_marks.mp hua).2.2
  obtain ⟨j,hj⟩ := Nat.dvd_sub (mem_marks.mp hvb).2.2 (mem_marks.mp hub).2.2
  have hi3 : i≤3 := by
    by_contra! hh
    have hm := Nat.mul_le_mul_left a (show 4≤i by omega)
    omega
  have hj3 : j≤3 := by
    by_contra! hh
    have hm := Nat.mul_le_mul_left b (show 4≤j by omega)
    omega
  interval_cases i <;> interval_cases j <;> omega

/-- At most one common point on each half of the same strict window. -/
theorem common_marks_le_two {k N a b : Nat}
    (ha : 3*N≤8*a) (hb : 3*N≤8*b) (has : 2*a<N) (hbs : 2*b<N)
    (hne : a≠b) :
    (marks k N a ∩ marks k N b).card≤2 := by
  let f : Nat → Nat := fun z => if 2*(z-k)≤3*N then 0 else 1
  have hc := card_le_card_of_injOn
    (s:=marks k N a ∩ marks k N b) (t:=({0,1}:Finset Nat)) f
    (by
      intro z _
      by_cases hz : 2*(z-k)≤3*N <;> simp [f,hz])
    (by
      intro u hu v hv he
      have hu' := mem_inter.mp (show u∈marks k N a ∩ marks k N b from hu)
      have hv' := mem_inter.mp (show v∈marks k N a ∩ marks k N b from hv)
      obtain ⟨hul,huh,_⟩ := mem_marks.mp hu'.1
      obtain ⟨hvl,hvh,_⟩ := mem_marks.mp hv'.1
      by_contra hneq
      have hg : 3*N≤2*(v-u) ∨ 3*N≤2*(u-v) := by
        rcases lt_or_gt_of_ne hneq with h|h
        · exact Or.inl (common_gap_large ha hb has hbs hne h hu'.1 hv'.1 hu'.2 hv'.2)
        · exact Or.inr (common_gap_large ha hb has hbs hne h hv'.1 hu'.1 hv'.2 hu'.2)
      by_cases hU : 2*(u-k)≤3*N <;> by_cases hV : 2*(v-k)≤3*N
      all_goals simp [f,hU,hV] at he
      all_goals omega)
  have htwo : ({0,1}:Finset Nat).card=2 := by decide
  omega

/-- Two small exceptional rows each need four of at most five holes.
Their three-point intersection violates the common-gap bound. -/
theorem small_bad_unique {k N a b c : Nat} {S : Finset Nat}
    (hlo : ∀ d∈S,3*N≤8*d) (hpos : ∀ d∈S,0<d)
    (hH : (holes k N S a).card≤5)
    (hb : b∈badStrides S N a) (hc : c∈badStrides S N a)
    (hbs : 2*b<N) (hcs : 2*c<N) : b=c := by
  by_contra hne
  have hb' := mem_filter.mp hb
  have hc' := mem_filter.mp hc
  obtain ⟨X,hXH,hXb,hX,_⟩ :=
    two_triple_holes hb'.1 (hpos b hb'.1) hb'.2.1 hbs
  obtain ⟨Y,hYH,hYc,hY,_⟩ :=
    two_triple_holes hc'.1 (hpos c hc'.1) hc'.2.1 hcs
  have hU := card_le_card (union_subset hXH hYH)
  have hI : X∩Y ⊆ marks k N b ∩ marks k N c := by
    intro z hz
    obtain ⟨hzX,hzY⟩ := mem_inter.mp hz
    exact mem_inter.mpr ⟨hXb hzX,hYc hzY⟩
  have hIc := card_le_card hI
  have htwo := common_marks_le_two (k:=k) (hlo b hb'.1) (hlo c hc'.1) hbs hcs hne
  have hsum := card_union_add_card_inter X Y
  omega

/-- Exact grid slice. The lower bound is deliberately strict at the
previous integer; it permits positive quotient rounding without division
of a real profile. -/
theorem grid_slice_card (T : Finset Nat) {a L K : Nat} (ha : 0<a) (hL : 0<L)
    (hd : ∀ c∈T,a∣2*c)
    (hl : ∀ c∈T,(L-1)*a<2*c)
    (hu : ∀ c∈T,2*c<(K+1)*a) :
    T.card≤(Icc L K : Finset Nat).card := by
  apply card_le_card_of_injOn (fun c => 2*c/a)
  · intro c hc
    have he := Nat.div_mul_cancel (hd c hc)
    have hlow : L≤2*c/a := by
      by_contra! hh
      have hm := Nat.mul_le_mul_right a (show 2*c/a≤L-1 by omega)
      rw [he] at hm
      exact (Nat.not_le_of_gt (hl c hc)) hm
    have hhigh : 2*c/a≤K := by
      by_contra! hh
      have hm := Nat.mul_le_mul_right a (show K+1≤2*c/a by omega)
      rw [he] at hm
      exact (Nat.not_le_of_gt (hu c hc)) hm
    exact mem_Icc.mpr ⟨hlow,hhigh⟩
  · intro c hc d hd' he
    have hc' := Nat.div_mul_cancel (hd c hc)
    have hd'' := Nat.div_mul_cancel (hd d hd')
    change 2*c/a=2*d/a at he
    rw [he] at hc'
    omega

/-- Cardinality of a complete strict row, when the width is at most L
times its stride. Both strict endpoints are used. -/
theorem row_card_le_width {k N a L : Nat} (ha : 0<a)
    (hw : 3*N≤L*a) : (marks k N a).card≤L := by
  have hk := Nat.mod_add_div k a
  rw [Nat.mul_comm a (k/a)] at hk
  have hmod := Nat.mod_lt k ha
  have lower : ∀ z∈marks k N a,k/a<z/a := by
    intro z hz
    have hz' := mem_marks.mp hz
    have hd := Nat.div_mul_cancel hz'.2.2
    by_contra! hh
    have hm := Nat.mul_le_mul_right a hh
    rw [hd] at hm
    omega
  have upper : ∀ z∈marks k N a,z/a≤k/a+L := by
    intro z hz
    have hz' := mem_marks.mp hz
    have hd := Nat.div_mul_cancel hz'.2.2
    by_contra! hh
    have hm := Nat.mul_le_mul_right a (show k/a+L+1≤z/a by omega)
    simp only [Nat.add_mul,Nat.one_mul,hd] at hm
    omega
  have hc := card_le_card_of_injOn (s:=marks k N a) (t:=range L)
    (fun z => z/a-k/a-1)
    (by
      intro z hz
      exact mem_range.mpr (by have := lower z hz; have := upper z hz; omega))
    (by
      intro u hu v hv he
      have hu' := lower u hu
      have hv' := lower v hv
      have hq : u/a=v/a := by omega
      have hdu := Nat.div_mul_cancel (mem_marks.mp hu).2.2
      have hdv := Nat.div_mul_cancel (mem_marks.mp hv).2.2
      rw [hq] at hdu
      exact hdu.symm.trans hdv)
  simpa only [card_range] using hc

def secondary (S : Finset Nat) (N a b : Nat) : Finset Nat :=
  (badStrides S N a).filter fun c => b∣2*c

def offGrid (S : Finset Nat) (N a b : Nat) : Finset Nat :=
  (badStrides S N a).filter fun c => ¬b∣2*c

/-- Hole-pair witnesses for off-grid rows must lie outside the pair pool
of the secondary row. Retain the full actual overlap, not just its size. -/
theorem off_grid_pair_cap {k N a b : Nat} {S : Finset Nat}
    (hstride : ∀ c∈S,0<c ∧ c≤N)
    (hhalf : ∀ c∈offGrid S N a b,N≤2*c) :
    (offGrid S N a b).card + (holes k N S a ∩ marks k N b).card.choose 2
      ≤ (holes k N S a).card.choose 2 := by
  classical
  let H := holes k N S a
  let F := H∩marks k N b
  let T := offGrid S N a b
  let Q := holePairs H \ holePairs F
  have hsub : holePairs F ⊆ holePairs H := by
    intro p hp
    obtain ⟨hm,hlt⟩ := mem_filter.mp hp
    obtain ⟨h1,h2⟩ := mem_product.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_inter.mp h1).1,(mem_inter.mp h2).1⟩,hlt⟩
  have witness : ∀ c∈T,∃ p∈Q,p.2-p.1=c ∨ p.2-p.1=2*c := by
    intro c hc
    have hc' := mem_filter.mp hc
    have hd := mem_filter.mp hc'.1
    obtain ⟨hpos,hN⟩ := hstride c hd.1
    have hlt : c<N := by have := hd.2.2; omega
    obtain ⟨h0,h1,h2⟩ := first_triple (k:=k) hpos hlt
    obtain ⟨u,hu,v,hv,_,huv,_,hg,_,_⟩ :=
      bad_triple_holes hd.1 hpos hd.2.1 h0 h1 h2
    have hpair : (u,v)∈holePairs H :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,huv⟩
    have hnot : (u,v)∉holePairs F := by
      intro hh
      obtain ⟨hm,_⟩ := mem_filter.mp hh
      obtain ⟨huF,hvF⟩ := mem_product.mp hm
      have hp := Nat.dvd_sub (mem_marks.mp (mem_inter.mp hvF).2).2.2
        (mem_marks.mp (mem_inter.mp huF).2).2.2
      apply hc'.2
      rcases hg with he|he
      · rw [he] at hp
        exact Nat.dvd_trans hp (Nat.dvd_mul_left c 2)
      · rwa [he] at hp
    exact ⟨(u,v),mem_sdiff.mpr ⟨hpair,hnot⟩,hg⟩
  let f : Nat → Nat×Nat := fun c =>
    if hc : c∈T then Classical.choose (witness c hc) else (0,0)
  have hf : ∀ c∈T,f c∈Q ∧ ((f c).2-(f c).1=c ∨ (f c).2-(f c).1=2*c) := by
    intro c hc
    simpa [f,hc] using Classical.choose_spec (witness c hc)
  have hinj : Set.InjOn f (↑T : Set Nat) := by
    intro c hc d hd he
    have hc' := mem_filter.mp (mem_filter.mp (show c∈T from hc)).1
    have hd' := mem_filter.mp (mem_filter.mp (show d∈T from hd)).1
    have hcN : c<N := by have := (hstride c hc'.1).2; have := hc'.2.2; omega
    have hdN : d<N := by have := (hstride d hd'.1).2; have := hd'.2.2; omega
    have hfc := (hf c hc).2
    rw [he] at hfc
    exact gap_code_injective hcN hdN (hhalf c hc) (hhalf d hd) hfc (hf d hd).2
  have hcard := card_le_card_of_injOn f (fun c hc => (hf c hc).1) hinj
  have hsum := card_sdiff_add_card_eq_card hsub
  have hh : (holePairs H).card=H.card.choose 2 := by
    unfold holePairs
    exact Finset.card_product_filter_lt
  have hF : (holePairs F).card=F.card.choose 2 := by
    unfold holePairs
    exact Finset.card_product_filter_lt
  rw [hh,hF] at hsum
  change T.card + F.card.choose 2 ≤ H.card.choose 2
  change Q.card + F.card.choose 2 = H.card.choose 2 at hsum
  omega

/-- The actual hole overlap equals the row difference. -/
theorem hole_inter_eq {k N a b : Nat} {S : Finset Nat} (hb : b∈S) :
    holes k N S a ∩ marks k N b = marks k N b \ marks k N a := by
  ext z
  simp only [holes,mem_inter,mem_sdiff]
  constructor
  · rintro ⟨⟨_,hn⟩,hz⟩
    exact ⟨hz,hn⟩
  · rintro ⟨hz,hn⟩
    exact ⟨⟨row_subset hb hz,hn⟩,hz⟩

/-- Five holes, two grids. If a small exceptional b exists, four holes
belong to its row. In the thin case at most two large secondary-grid
strides and four off-grid strides remain. In the thick case all five
holes lie on b and no off-grid stride is possible. -/
theorem five_hole_small_capacity {k N a b : Nat} {S : Finset Nat}
    (ha0 : 0<a) (haS : a∈S) (has : 2*a<N)
    (hstride : ∀ c∈S,0<c ∧ c≤N) (hlo : ∀ c∈S,3*N≤8*c)
    (hH : (holes k N S a).card≤5)
    (hb : b∈badStrides S N a) (hbs : 2*b<N) : S.card≤12 := by
  classical
  have hb' := mem_filter.mp hb
  have hb0 := (hstride b hb'.1).1
  have hne : a≠b := by
    intro he
    subst b
    exact hb'.2.1 ⟨2,by omega⟩
  have hpos : ∀ c∈S,0<c := fun c hc => (hstride c hc).1
  have hlarge : ∀ c∈badStrides S N a,c≠b → N≤2*c := by
    intro c hc hcb
    by_contra! hh
    exact hcb (small_bad_unique hlo hpos hH hc hb hh hbs)
  let F := holes k N S a ∩ marks k N b
  obtain ⟨Z,hZH,hZb,hZc,_⟩ := two_triple_holes hb'.1 hb0 hb'.2.1 hbs
  have hZF : Z⊆F := fun z hz => mem_inter.mpr ⟨hZH hz,hZb hz⟩
  have hF4 : 4≤F.card := by have := card_le_card hZF; omega
  have hHF : F.card≤(holes k N S a).card :=
    card_le_card (inter_subset_left : F⊆holes k N S a)
  have hprim : (goodStrides S a).card≤4 := by
    have h := grid_slice_card (goodStrides S a) (a:=a) (L:=2) (K:=5) ha0 (by decide)
      (fun c hc => (mem_filter.mp hc).2)
      (by
        intro c hc
        have hl := hlo c (mem_filter.mp hc).1
        omega)
      (by
        intro c hc
        have hn := (hstride c (mem_filter.mp hc).1).2
        have hl := hlo a haS
        omega)
    have hv : (Icc (2:Nat) 5).card=4 := by decide
    omega
  have hhalf : ∀ c∈offGrid S N a b,N≤2*c := by
    intro c hc
    have hc' := mem_filter.mp hc
    apply hlarge c hc'.1
    intro he
    subst c
    exact hc'.2 ⟨2,by omega⟩
  have hoff := off_grid_pair_cap (k:=k) hstride hhalf
  change (offGrid S N a b).card+F.card.choose 2≤(holes k N S a).card.choose 2 at hoff
  have hpart : (secondary S N a b).card+(offGrid S N a b).card=
      (badStrides S N a).card := by
    unfold secondary offGrid
    exact card_filter_add_card_filter_not (fun c : Nat => b∣2*c)
  have hcap := stride_cover_card S N a
  have hHchoose := Nat.choose_le_choose 2 hH
  have h10 : (5:Nat).choose 2=10 := by decide
  by_cases hthick : 5*b≤2*N
  · have hn : 7*b<3*N := by omega
    have hr := run_card (k:=k) (L:=7) hb0 hn
    have htwo := common_marks_le_two (k:=k) (hlo a haS) (hlo b hb'.1) has hbs hne
    have hF5 : 5≤F.card := by
      change 5≤(holes k N S a ∩ marks k N b).card
      rw [hole_inter_eq hb'.1,Finset.card_sdiff]
      omega
    have hFchoose := Nat.choose_le_choose 2 hF5
    have hsec : (secondary S N a b).card≤5 := by
      have hsub : secondary S N a b ⊆ goodStrides S b := by
        intro c hc
        have hc' := mem_filter.mp hc
        exact mem_filter.mpr ⟨(mem_filter.mp hc'.1).1,hc'.2⟩
      exact (card_le_card hsub).trans
        (good_card_le hb0 hstride (by have := hlo b hb'.1; omega : 2*N<(5+1)*b))
    omega
  · have hFchoose := Nat.choose_le_choose 2 hF4
    have h6 : (4:Nat).choose 2=6 := by decide
    have hmem : b∈secondary S N a b := mem_filter.mpr ⟨hb,⟨2,by omega⟩⟩
    have hsec : (secondary S N a b).card≤3 := by
      have h := grid_slice_card ((secondary S N a b).erase b) (a:=b) (L:=3) (K:=4)
        hb0 (by decide)
        (by
          intro c hc
          exact (mem_filter.mp (mem_erase.mp hc).2).2)
        (by
          intro c hc
          obtain ⟨hne',hc'⟩ := mem_erase.mp hc
          have hl := hlarge c (mem_filter.mp hc').1 hne'
          omega)
        (by
          intro c hc
          have hc' := (mem_erase.mp hc).2
          have hn := (hstride c (mem_filter.mp (mem_filter.mp hc').1).1).2
          omega)
      rw [card_erase_of_mem hmem] at h
      have hv : (Icc (3:Nat) 4).card=2 := by decide
      omega
    omega

/-- A seven-hit obstruction has only one short stride, necessarily the
seven-hit row itself. The all-large-except-one case is still open. -/
theorem seven_hit_unique_small {k N a c : Nat} {S : Finset Nat}
    (hstride : ∀ d∈S,0<d ∧ d≤N) (ha : a∈S) (hc : c∈S)
    (hg : (Nbr (marks k N) S).card≤12) (hS : 13≤S.card)
    (hseven : 7≤(marks k N a).card) (hcs : 2*c<N) : c=a := by
  have hlo : ∀ d∈S,3*N≤8*d := fun d hd =>
    (thirteen_seven_hit_gate hstride hd hg hS).2
  have has : 2*a<N := by
    by_contra! hh
    have h := row_card_le_width (k:=k) (L:=6) (hstride a ha).1
      (by omega : 3*N≤6*a)
    omega
  have hH : (holes k N S a).card≤5 := by
    have := holes_card_add (k:=k) (N:=N) ha
    omega
  by_contra hne
  have hbad : ¬a∣2*c := by
    intro hd
    obtain ⟨j,hj⟩ := hd
    have h1 : 1<j := by
      by_contra! hh
      have hm := Nat.mul_le_mul_left a hh
      have hl := hlo c hc
      omega
    have h3 : j<3 := by
      by_contra! hh
      have hm := Nat.mul_le_mul_left a hh
      have hl := hlo a ha
      omega
    have hj2 : j=2 := by omega
    rw [hj2] at hj
    omega
  have hN : c≠N := by omega
  have hb : c∈badStrides S N a := mem_filter.mpr ⟨hc,hbad,hN⟩
  have h := five_hole_small_capacity (hstride a ha).1 ha has hstride hlo hH hb hcs
  omega

theorem lower_gate_falsifier :
    (marks 11 9 3 ∩ marks 11 9 4) = ({12,24,36}:Finset Nat) := by decide

theorem thick_actual_control :
    (holes 25 13 ({5,6}:Finset Nat) 6 ∩ marks 25 13 5).card=5 := by decide

#print axioms common_gap_large
#print axioms common_marks_le_two
#print axioms small_bad_unique
#print axioms grid_slice_card
#print axioms row_card_le_width
#print axioms off_grid_pair_cap
#print axioms hole_inter_eq
#print axioms five_hole_small_capacity
#print axioms seven_hit_unique_small
#print axioms lower_gate_falsifier
#print axioms thick_actual_control

end Erdos650.MinimalDual.DenseTrack.FiveHole
