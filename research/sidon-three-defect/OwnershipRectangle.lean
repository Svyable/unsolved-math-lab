import OwnedOverlapMatching

/-! Cross-distance rectangle packing for disjoint ownership edges.
    This extends the exact finite matching interface, not its admitted
    asymptotic research ancestors. -/
namespace OwnedOverlap
namespace Rectangle

def Seam (L R : List Nat) (N d : Nat) : Prop :=
  ∃ a ∈ L, ∃ b ∈ R, d + b = N + a

def Edge (L R B : List Nat) (N p q : Nat) : Prop :=
  p ∈ B ∧ q ∈ B ∧
    ((p < q ∧ Seam L R N (q-p)) ∨ (q < p ∧ Seam L R N (p-q)))

def Matching (L R B : List Nat) (N : Nat) : Prop :=
  ∀ {p q r : Nat}, Edge L R B N p q → Edge L R B N p r → q = r

/-- A distance already realized by a pair not wholly in the bulk. -/
def OutsideGap (A B : List Nat) (d : Nat) : Prop :=
  ∃ p ∈ A, ∃ q ∈ A, p < q ∧ (p ∉ B ∨ q ∉ B) ∧ q = p + d

def Mask (A L R B : List Nat) (N d : Nat) : Prop :=
  OutsideGap A B d ∨ Seam L R N d

theorem edge_symm {L R B : List Nat} {N p q : Nat}
    (e : Edge L R B N p q) : Edge L R B N q p := by
  exact ⟨e.2.1, e.1, e.2.2.symm⟩

theorem edge_of_seam {L R B : List Nat} {N p q : Nat}
    (hp : p ∈ B) (hq : q ∈ B) (h : p < q)
    (hs : Seam L R N (q-p)) : Edge L R B N p q :=
  ⟨hp, hq, Or.inl ⟨h, hs⟩⟩

/-- The seam/edge abstraction recovers the concrete enumerator of PR 67. -/
theorem forward_edge_iff {L R B : List Nat} {N p q : Nat} (h : p < q) :
    Edge L R B N p q ↔ ∃ a ∈ L, ∃ b ∈ R,
      (a,b,p,q) ∈ overlapTriples L R B N := by
  constructor
  · rintro ⟨hp,hq,he⟩
    rcases he with ⟨_,a,ha,b,hb,he⟩ | ⟨hbad,_⟩
    · exact ⟨a,ha,b,hb,mem_overlap.mpr ⟨ha,hb,hp,hq,by omega⟩⟩
    · omega
  · rintro ⟨a,ha,b,hb,hm⟩
    obtain ⟨_,_,hp,hq,he⟩ := mem_overlap.mp hm
    exact edge_of_seam hp hq h ⟨a,ha,b,hb,by omega⟩

/-- An actual bulk difference cannot already be owned by a nonbulk pair. -/
theorem bulk_avoids_outside {A B : List Nat} {p q : Nat}
    (hS : SumUnique A) (hB : ∀ z ∈ B, z ∈ A)
    (hp : p ∈ B) (hq : q ∈ B) (h : p < q) :
    ¬ OutsideGap A B (q-p) := by
  rintro ⟨u,hu,v,hv,huv,hout,he⟩
  have hEq : q + u = v + p := by omega
  obtain ⟨rfl,rfl⟩ := difference_unique hS (hB p hp) (hB q hq) hu hv h huv hEq
  exact hout.elim (fun hn => hn hp) (fun hn => hn hq)

/-- A cross distance touching one member of a disjoint matching cannot be a
    seam demand, even if the demand was previously classified as unowned. -/
theorem cross_avoids_seam {L R B : List Nat} {N p q partner : Nat}
    (hm : Matching L R B N) (e : Edge L R B N p partner)
    (hq : q ∈ B) (hpq : p < q) (hne : q ≠ partner) :
    ¬ Seam L R N (q-p) := by
  intro hs
  exact hne (hm (edge_of_seam e.1 hq hpq hs) e)

theorem cross_avoids_mask {A L R B : List Nat} {N p q partner : Nat}
    (hS : SumUnique A) (hB : ∀ z ∈ B, z ∈ A)
    (hm : Matching L R B N) (e : Edge L R B N p partner)
    (hq : q ∈ B) (hpq : p < q) (hne : q ≠ partner) :
    ¬ Mask A L R B N (q-p) := by
  intro hm'
  exact hm'.elim (bulk_avoids_outside hS hB e.1 hq hpq)
    (cross_avoids_seam hm e hq hpq hne)

/-- If any cross slot is a seam, there is a third actual ownership edge;
    thus the graph cannot be a matching. No missing-distance premise. -/
theorem cross_seam_forces_branch {L R B : List Nat} {N p q partner : Nat}
    (e : Edge L R B N p partner) (hq : q ∈ B) (hpq : p < q)
    (hne : q ≠ partner) (hs : Seam L R N (q-p)) :
    ∃ r s t : Nat, Edge L R B N r s ∧ Edge L R B N r t ∧ s ≠ t := by
  exact ⟨p,q,partner,edge_of_seam e.1 hq hpq hs,e,hne⟩

/-- Two nonoverlapping forward ownership intervals force four forbidden-mask
    avoiding slots, with all four lengths different. -/
theorem rectangle_mask {A L R B : List Nat} {N x y u v : Nat}
    (hS : SumUnique A) (hB : ∀ z ∈ B, z ∈ A)
    (hm : Matching L R B N) (e : Edge L R B N x y)
    (f : Edge L R B N u v) (hxy : x < y) (hyu : y < u) (huv : u < v) :
    let d₁ := y-x
    let d₂ := v-u
    let t := u-y
    d₁ ≠ d₂ ∧ ¬ Mask A L R B N t ∧ ¬ Mask A L R B N (t+d₁) ∧
      ¬ Mask A L R B N (t+d₂) ∧ ¬ Mask A L R B N (t+d₁+d₂) := by
  dsimp
  have hne : y-x ≠ v-u := by
    intro he
    have hEq : y+u = v+x := by omega
    obtain ⟨h,_⟩ := difference_unique hS (hB x e.1) (hB y e.2.1)
      (hB u f.1) (hB v f.2.1) hxy huv hEq
    omega
  have h₁ := cross_avoids_mask hS hB hm (edge_symm e) f.1 hyu (by omega)
  have h₂ := cross_avoids_mask hS hB hm e f.1 (by omega) (by omega)
  have h₃ := cross_avoids_mask hS hB hm (edge_symm e) f.2.1 (by omega) (by omega)
  have h₄ := cross_avoids_mask hS hB hm e f.2.1 (by omega) (by omega)
  have eq₂ : u-x = (u-y)+(y-x) := by omega
  have eq₃ : v-y = (u-y)+(v-u) := by omega
  have eq₄ : v-x = (u-y)+(y-x)+(v-u) := by omega
  rw [eq₂] at h₂
  rw [eq₃] at h₃
  rw [eq₄] at h₄
  exact ⟨hne,h₁,h₂,h₃,h₄⟩

def pick (x y : Nat) (i : Bool) : Nat := if i then y else x

theorem pick_mem {L R B : List Nat} {N x y : Nat}
    (e : Edge L R B N x y) (i : Bool) : pick x y i ∈ B := by
  cases i
  · exact e.1
  · exact e.2.1

theorem pick_bounds {x y : Nat} (h : x < y) (i : Bool) :
    x ≤ pick x y i ∧ pick x y i ≤ y := by
  cases i <;> simp [pick] <;> omega

/-- Matching plus orientation recovers an entire owner edge and corner
    selector from any one of its vertices. -/
theorem pick_edge_unique {L R B : List Nat} {N x y u v : Nat}
    (hm : Matching L R B N) (e : Edge L R B N x y)
    (f : Edge L R B N u v) (hxy : x < y) (huv : u < v)
    {i j : Bool} (h : pick x y i = pick u v j) :
    x = u ∧ y = v ∧ i = j := by
  cases i <;> cases j <;> simp [pick] at h
  · subst u
    exact ⟨rfl,hm e f,rfl⟩
  · subst v
    have he := hm e (edge_symm f)
    exfalso
    omega
  · subst u
    have he := hm (edge_symm e) f
    exfalso
    omega
  · subst v
    exact ⟨hm (edge_symm e) (edge_symm f),rfl,rfl⟩

/-- Global injection: a cross-distance slot determines BOTH separated owner
    edges and the two selected corners.  In particular two distinct ordered
    pairs of matched owner edges cannot share any of their four slots. -/
theorem rectangle_slot_injective {A L R B : List Nat}
    {N x y u v x' y' u' v' : Nat}
    (hS : SumUnique A) (hB : ∀ z ∈ B, z ∈ A) (hm : Matching L R B N)
    (e : Edge L R B N x y) (f : Edge L R B N u v)
    (e' : Edge L R B N x' y') (f' : Edge L R B N u' v')
    (hxy : x < y) (hyu : y < u) (huv : u < v)
    (hxy' : x' < y') (hyu' : y' < u') (huv' : u' < v')
    {i j i' j' : Bool}
    (he : pick u v j - pick x y i = pick u' v' j' - pick x' y' i') :
    x = x' ∧ y = y' ∧ u = u' ∧ v = v' ∧ i = i' ∧ j = j' := by
  have hpx := pick_bounds hxy i
  have hpu := pick_bounds huv j
  have hpx' := pick_bounds hxy' i'
  have hpu' := pick_bounds huv' j'
  have h1 : pick x y i < pick u v j := by omega
  have h2 : pick x' y' i' < pick u' v' j' := by omega
  have heq : pick u v j + pick x' y' i' = pick u' v' j' + pick x y i := by omega
  obtain ⟨hx,hu⟩ := difference_unique hS
    (hB _ (pick_mem e i)) (hB _ (pick_mem f j))
    (hB _ (pick_mem e' i')) (hB _ (pick_mem f' j')) h1 h2 heq
  obtain ⟨ha,hb,hi⟩ := pick_edge_unique hm e e' hxy hxy' hx
  obtain ⟨hc,hd,hj⟩ := pick_edge_unique hm f f' huv huv' hu
  exact ⟨ha,hb,hc,hd,hi,hj⟩

#print axioms forward_edge_iff
#print axioms bulk_avoids_outside
#print axioms cross_avoids_seam
#print axioms cross_seam_forces_branch
#print axioms rectangle_mask
#print axioms rectangle_slot_injective

/-! All pairs, including nested or interleaved intervals. -/

def gap (p q : Nat) : Nat := if p < q then q-p else p-q

theorem gap_unique_unordered {A : List Nat} {p q r s : Nat}
    (hS : SumUnique A) (hp : p ∈ A) (hq : q ∈ A)
    (hr : r ∈ A) (hs : s ∈ A) (_hpq : p ≠ q) (_hrs : r ≠ s)
    (he : gap p q = gap r s) :
    (p = r ∧ q = s) ∨ (p = s ∧ q = r) := by
  unfold gap at he
  split at he <;> split at he
  · exact Or.inl (difference_unique hS hp hq hr hs (by omega) (by omega) (by omega))
  · exact Or.inr (difference_unique hS hp hq hs hr (by omega) (by omega) (by omega))
  · have h := difference_unique hS hq hp hr hs (by omega) (by omega) (by omega)
    exact Or.inr ⟨h.2,h.1⟩
  · have h := difference_unique hS hq hp hs hr (by omega) (by omega) (by omega)
    exact Or.inl ⟨h.2,h.1⟩

theorem pick_edge {L R B : List Nat} {N x y : Nat}
    (e : Edge L R B N x y) (i : Bool) :
    Edge L R B N (pick x y i) (pick x y (!i)) := by
  cases i
  · exact e
  · exact edge_symm e

theorem cross_picks_ne {L R B : List Nat} {N x y u v : Nat}
    (hm : Matching L R B N) (e : Edge L R B N x y)
    (f : Edge L R B N u v) (hxy : x < y) (huv : u < v)
    (hxu : x < u) (i j : Bool) : pick x y i ≠ pick u v j := by
  intro h
  have hh := pick_edge_unique hm e f hxy huv h
  omega

theorem all_slot_avoids_mask {A L R B : List Nat} {N x y u v : Nat}
    (hS : SumUnique A) (hB : ∀ z ∈ B, z ∈ A)
    (hm : Matching L R B N) (e : Edge L R B N x y)
    (f : Edge L R B N u v) (hxy : x < y) (huv : u < v)
    (hxu : x < u) (i j : Bool) :
    ¬ Mask A L R B N (gap (pick x y i) (pick u v j)) := by
  have hne := cross_picks_ne hm e f hxy huv hxu i j
  unfold gap
  split
  · exact cross_avoids_mask hS hB hm (pick_edge e i) (pick_mem f j)
      (by assumption) (Ne.symm (cross_picks_ne hm e f hxy huv hxu (!i) j))
  · exact cross_avoids_mask hS hB hm (pick_edge f j) (pick_mem e i)
      (by omega) (cross_picks_ne hm e f hxy huv hxu i (!j))

/-- Even interleaved/nested pairs use globally distinct absolute cross gaps. -/
theorem all_slot_injective {A L R B : List Nat}
    {N x y u v x' y' u' v' : Nat}
    (hS : SumUnique A) (hB : ∀ z ∈ B, z ∈ A) (hm : Matching L R B N)
    (e : Edge L R B N x y) (f : Edge L R B N u v)
    (e' : Edge L R B N x' y') (f' : Edge L R B N u' v')
    (hxy : x < y) (huv : u < v) (hxu : x < u)
    (hxy' : x' < y') (huv' : u' < v') (hxu' : x' < u')
    {i j i' j' : Bool}
    (he : gap (pick x y i) (pick u v j) = gap (pick x' y' i') (pick u' v' j')) :
    x = x' ∧ y = y' ∧ u = u' ∧ v = v' ∧ i = i' ∧ j = j' := by
  have h := gap_unique_unordered hS
    (hB _ (pick_mem e i)) (hB _ (pick_mem f j))
    (hB _ (pick_mem e' i')) (hB _ (pick_mem f' j'))
    (cross_picks_ne hm e f hxy huv hxu i j)
    (cross_picks_ne hm e' f' hxy' huv' hxu' i' j') he
  rcases h with ⟨hx,hu⟩ | ⟨hx,hu⟩
  · obtain ⟨ha,hb,hi⟩ := pick_edge_unique hm e e' hxy hxy' hx
    obtain ⟨hc,hd,hj⟩ := pick_edge_unique hm f f' huv huv' hu
    exact ⟨ha,hb,hc,hd,hi,hj⟩
  · have hh := pick_edge_unique hm e f' hxy huv' hx
    have hk := pick_edge_unique hm f e' huv hxy' hu
    omega

structure RectPair where
  x : Nat
  y : Nat
  u : Nat
  v : Nat
  deriving DecidableEq

structure Slot where
  pair : RectPair
  i : Bool
  j : Bool
  deriving DecidableEq

def RectPair.Valid (L R B : List Nat) (N H : Nat) (p : RectPair) : Prop :=
  Edge L R B N p.x p.y ∧ Edge L R B N p.u p.v ∧
  p.x < p.y ∧ p.u < p.v ∧ p.x < p.u ∧
  p.y ≤ p.x + H ∧ p.v ≤ p.x + H

def corners (p : RectPair) : List Slot :=
  [⟨p,false,false⟩,⟨p,false,true⟩,⟨p,true,false⟩,⟨p,true,true⟩]

def slots (ps : List RectPair) : List Slot := ps.flatMap corners

def Slot.dist (s : Slot) : Nat :=
  gap (pick s.pair.x s.pair.y s.i) (pick s.pair.u s.pair.v s.j)

theorem corners_pair {p : RectPair} {s : Slot} (h : s ∈ corners p) : s.pair = p := by
  simp [corners] at h
  rcases h with h | h | h | h <;> cases h <;> rfl

theorem slots_pair {ps : List RectPair} {s : Slot} (h : s ∈ slots ps) : s.pair ∈ ps := by
  obtain ⟨p,hp,hs⟩ := List.mem_flatMap.mp h
  simpa only [corners_pair hs] using hp

theorem slots_length (ps : List RectPair) : (slots ps).length = 4 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (corners p ++ slots ps).length = 4 * (ps.length + 1)
    rw [List.length_append, ih]
    change 4 + 4 * ps.length = 4 * (ps.length + 1)
    omega

theorem corners_nodup (p : RectPair) : (corners p).Nodup := by
  simp [corners, List.nodup_cons]

theorem slots_nodup {ps : List RectPair} (h : ps.Nodup) : (slots ps).Nodup := by
  induction ps with
  | nil => simp [slots]
  | cons p ps ih =>
    obtain ⟨hn,hp⟩ := List.nodup_cons.mp h
    change (corners p ++ slots ps).Nodup
    apply List.nodup_append.mpr
    refine ⟨corners_nodup p, ih hp, ?_⟩
    intro a ha b hb he
    subst b
    have hh := slots_pair hb
    rw [corners_pair ha] at hh
    exact hn hh

/-- A finite list of available positive gap slots; classical decision is
    only for membership, not an extra mathematical assumption. -/
noncomputable def available (A L R B : List Nat) (N H : Nat) : List Nat := by
  classical
  exact (List.range (H+1)).filter (fun d => decide (0 < d ∧ ¬ Mask A L R B N d))

theorem slot_in_available {A L R B : List Nat} {N H : Nat} {s : Slot}
    (hS : SumUnique A) (hB : ∀ z ∈ B, z ∈ A) (hm : Matching L R B N)
    (h : s.pair.Valid L R B N H) :
    s.dist ∈ available A L R B N H := by
  classical
  obtain ⟨e,f,hxy,huv,hxu,hy,hv⟩ := h
  have hn := cross_picks_ne hm e f hxy huv hxu s.i s.j
  have hx := pick_bounds hxy s.i
  have hu := pick_bounds huv s.j
  have hnot := all_slot_avoids_mask hS hB hm e f hxy huv hxu s.i s.j
  have hpos : 0 < s.dist := by unfold Slot.dist gap; split <;> omega
  have hle : s.dist ≤ H := by unfold Slot.dist gap; split <;> omega
  unfold available
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hpos,hnot⟩⟩

/-- Exact finite capacity: every distinct pair of matching edges contained
    in a width-H interval uses FOUR distinct available differences, globally
    across all such pairs, including nested and interleaved intervals. -/
theorem rectangle_budget {A L R B : List Nat} {N H : Nat}
    (hS : SumUnique A) (hB : ∀ z ∈ B, z ∈ A) (hm : Matching L R B N)
    (ps : List RectPair) (hn : ps.Nodup)
    (hv : ∀ p ∈ ps, p.Valid L R B N H) :
    4 * ps.length ≤ (available A L R B N H).length := by
  have hnd : ((slots ps).map Slot.dist).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp (slots_nodup hn))
    intro a b ha hb hne he
    obtain ⟨e,f,hxy,huv,hxu,_,_⟩ := hv a.pair (slots_pair ha)
    obtain ⟨e',f',hxy',huv',hxu',_,_⟩ := hv b.pair (slots_pair hb)
    obtain ⟨hx,hy,hu,hv,hi,hj⟩ := all_slot_injective hS hB hm e f e' f'
      hxy huv hxu hxy' huv' hxu' he
    apply hne
    cases a with
    | mk ap ai aj =>
      cases b with
      | mk bp bi bj =>
        cases ap
        cases bp
        simp only at hx hy hu hv hi hj
        subst_vars
        rfl
  have hsub : (slots ps).map Slot.dist ⊆ available A L R B N H := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hd
    exact slot_in_available hS hB hm (hv s.pair (slots_pair hs))
  have hcap := List.Nodup.length_le_of_subset hnd hsub
  simpa [slots_length] using hcap

#print axioms all_slot_injective
#print axioms all_slot_avoids_mask
#print axioms rectangle_budget

/-! A selected matching in an arbitrary (possibly branching) ownership graph.
    Its cross seam slots are charged to extra, unselected owner edges. -/

def Paired (partner : Nat → Nat) (x y : Nat) : Prop :=
  partner x = y ∧ partner y = x

theorem paired_pick_unique {partner : Nat → Nat} {x y u v : Nat}
    (e : Paired partner x y) (f : Paired partner u v)
    (hxy : x < y) (huv : u < v) {i j : Bool}
    (h : pick x y i = pick u v j) : x = u ∧ y = v ∧ i = j := by
  cases i <;> cases j <;> simp [pick] at h
  · subst u
    exact ⟨rfl,e.1.symm.trans f.1,rfl⟩
  · subst v
    have he := e.1.symm.trans f.2
    exfalso
    omega
  · subst u
    have he := e.2.symm.trans f.1
    exfalso
    omega
  · subst v
    exact ⟨e.2.symm.trans f.2,rfl,rfl⟩

theorem paired_cross_ne {partner : Nat → Nat} {x y u v : Nat}
    (e : Paired partner x y) (f : Paired partner u v)
    (hxy : x < y) (huv : u < v) (hxu : x < u) (i j : Bool) :
    pick x y i ≠ pick u v j := by
  intro he
  have hh := paired_pick_unique e f hxy huv he
  omega

theorem paired_cross_not_partner {partner : Nat → Nat} {x y u v : Nat}
    (e : Paired partner x y) (f : Paired partner u v)
    (hxy : x < y) (huv : u < v) (hxu : x < u) (i j : Bool) :
    partner (pick x y i) ≠ pick u v j := by
  have h : partner (pick x y i) = pick x y (!i) := by
    cases i
    · exact e.1
    · exact e.2
  rw [h]
  exact paired_cross_ne e f hxy huv hxu (!i) j

theorem selected_slot_injective {A L R B : List Nat} {partner : Nat → Nat}
    {N x y u v x' y' u' v' : Nat}
    (hS : SumUnique A) (hB : ∀ z ∈ B, z ∈ A)
    (e : Edge L R B N x y) (f : Edge L R B N u v)
    (e' : Edge L R B N x' y') (f' : Edge L R B N u' v')
    (pe : Paired partner x y) (pf : Paired partner u v)
    (pe' : Paired partner x' y') (pf' : Paired partner u' v')
    (hxy : x < y) (huv : u < v) (hxu : x < u)
    (hxy' : x' < y') (huv' : u' < v') (hxu' : x' < u')
    {i j i' j' : Bool}
    (he : gap (pick x y i) (pick u v j) = gap (pick x' y' i') (pick u' v' j')) :
    x = x' ∧ y = y' ∧ u = u' ∧ v = v' ∧ i = i' ∧ j = j' := by
  have h := gap_unique_unordered hS
    (hB _ (pick_mem e i)) (hB _ (pick_mem f j))
    (hB _ (pick_mem e' i')) (hB _ (pick_mem f' j'))
    (paired_cross_ne pe pf hxy huv hxu i j)
    (paired_cross_ne pe' pf' hxy' huv' hxu' i' j') he
  rcases h with ⟨hx,hu⟩ | ⟨hx,hu⟩
  · obtain ⟨ha,hb,hi⟩ := paired_pick_unique pe pe' hxy hxy' hx
    obtain ⟨hc,hd,hj⟩ := paired_pick_unique pf pf' huv huv' hu
    exact ⟨ha,hb,hc,hd,hi,hj⟩
  · have hh := paired_pick_unique pe pf' hxy huv' hx
    have hk := paired_pick_unique pf pe' huv hxy' hu
    omega

/-- A realized seam slot whose ordered owner pair is not a selected edge.
    The partner function need only agree on selected vertices. -/
def ExtraSeam (L R B : List Nat) (N : Nat) (partner : Nat → Nat) (d : Nat) : Prop :=
  ∃ p ∈ B, ∃ q ∈ B, p < q ∧ q-p = d ∧ Seam L R N d ∧ partner p ≠ q

noncomputable def extra (L R B : List Nat) (N H : Nat) (partner : Nat → Nat) : List Nat := by
  classical
  exact (List.range (H+1)).filter (fun d => decide (0 < d ∧ ExtraSeam L R B N partner d))

def RectPair.Selected (L R B : List Nat) (N H : Nat) (partner : Nat → Nat)
    (p : RectPair) : Prop :=
  p.Valid L R B N H ∧ Paired partner p.x p.y ∧ Paired partner p.u p.v

theorem selected_slot_in_union {A L R B : List Nat} {N H : Nat} {s : Slot}
    {partner : Nat → Nat}
    (hS : SumUnique A) (hB : ∀ z ∈ B, z ∈ A)
    (h : s.pair.Selected L R B N H partner) :
    s.dist ∈ available A L R B N H ++ extra L R B N H partner := by
  classical
  obtain ⟨⟨e,f,hxy,huv,hxu,hy,hv⟩,pe,pf⟩ := h
  let p := pick s.pair.x s.pair.y s.i
  let q := pick s.pair.u s.pair.v s.j
  have hne : p ≠ q := paired_cross_ne pe pf hxy huv hxu s.i s.j
  have hp : p ∈ B := pick_mem e s.i
  have hq : q ∈ B := pick_mem f s.j
  have hpx := pick_bounds hxy s.i
  have hqu := pick_bounds huv s.j
  have hpos : 0 < s.dist := by unfold Slot.dist gap; split <;> omega
  have hle : s.dist ≤ H := by unfold Slot.dist gap; split <;> omega
  have hout : ¬ OutsideGap A B s.dist := by
    change ¬ OutsideGap A B (gap p q)
    unfold gap
    split
    · exact bulk_avoids_outside hS hB hp hq (by assumption)
    · exact bulk_avoids_outside hS hB hq hp (by omega)
  by_cases hs : Seam L R N s.dist
  · apply List.mem_append.mpr
    right
    unfold extra
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hpos, ?_⟩⟩
    by_cases hpq : p < q
    · refine ⟨p,hp,q,hq,hpq,?_,hs,?_⟩
      · change q-p = gap p q
        simp [gap,hpq]
      · exact paired_cross_not_partner pe pf hxy huv hxu s.i s.j
    · have hqp : q < p := by omega
      refine ⟨q,hq,p,hp,hqp,?_,hs,?_⟩
      · change p-q = gap p q
        simp [gap,hpq]
      · have he : partner q = pick s.pair.u s.pair.v (!s.j) := by
          cases hJ : s.j <;> simp [q,pick,hJ] <;> first | exact pf.1 | exact pf.2
        rw [he]
        exact Ne.symm (paired_cross_ne pe pf hxy huv hxu s.i (!s.j))
  · apply List.mem_append.mpr
    left
    unfold available
    apply List.mem_filter.mpr
    exact ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hpos,fun h => h.elim hout hs⟩⟩

/-- Branching-corrected budget: the selected matching may be part of ANY
    ownership graph. Every cross slot is either an unmasked available
    difference or an actual extra seam edge, globally without repetition. -/
theorem selected_rectangle_budget {A L R B : List Nat} {N H : Nat}
    {partner : Nat → Nat} (hS : SumUnique A) (hB : ∀ z ∈ B, z ∈ A)
    (ps : List RectPair) (hn : ps.Nodup)
    (hv : ∀ p ∈ ps, p.Selected L R B N H partner) :
    4 * ps.length ≤ (available A L R B N H).length +
      (extra L R B N H partner).length := by
  have hnd : ((slots ps).map Slot.dist).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp (slots_nodup hn))
    intro a b ha hb hne he
    obtain ⟨⟨e,f,hxy,huv,hxu,_,_⟩,pe,pf⟩ := hv a.pair (slots_pair ha)
    obtain ⟨⟨e',f',hxy',huv',hxu',_,_⟩,pe',pf'⟩ := hv b.pair (slots_pair hb)
    obtain ⟨hx,hy,hu,hv,hi,hj⟩ := selected_slot_injective hS hB e f e' f'
      pe pf pe' pf' hxy huv hxu hxy' huv' hxu' he
    apply hne
    cases a with
    | mk ap ai aj =>
      cases b with
      | mk bp bi bj =>
        cases ap
        cases bp
        simp only at hx hy hu hv hi hj
        subst_vars
        rfl
  have hsub : (slots ps).map Slot.dist ⊆ available A L R B N H ++ extra L R B N H partner := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hd
    exact selected_slot_in_union hS hB (hv s.pair (slots_pair hs))
  have hcap := List.Nodup.length_le_of_subset hnd hsub
  simpa [slots_length] using hcap

#print axioms selected_slot_injective
#print axioms selected_slot_in_union
#print axioms selected_rectangle_budget

/-! A mask-cover obstruction, not just a scalar capacity inequality. -/

/-- Cross-gap pattern when the second lower endpoint is s above the first.
    This includes separated, nested, and interleaved placements. -/
def pattern (d₁ d₂ s : Nat) : List Nat :=
  [s,s+d₂,gap d₁ s,gap d₁ (s+d₂)]

theorem gap_translate (a b c : Nat) : gap (a+c) (b+c) = gap a b := by
  unfold gap
  split <;> split <;> omega

theorem pattern_slots {x y u v : Nat}
    (hxy : x < y) (huv : u < v) (hxu : x < u) :
    pattern (y-x) (v-u) (u-x) =
      [gap x u,gap x v,gap y u,gap y v] := by
  have hy : y = (y-x)+x := by omega
  have hu : u = (u-x)+x := by omega
  have hv : v = (u-x+(v-u))+x := by omega
  have h1 : gap x u = u-x := by simp [gap,hxu]
  have h2 : gap x v = u-x+(v-u) := by
    have hxv : x < v := by omega
    simp [gap,hxv]
    omega
  have h3 : gap y u = gap (y-x) (u-x) :=
    calc
      gap y u = gap ((y-x)+x) ((u-x)+x) := by congr 1 <;> omega
      _ = _ := gap_translate _ _ _
  have h4 : gap y v = gap (y-x) (u-x+(v-u)) :=
    calc
      gap y v = gap ((y-x)+x) ((u-x+(v-u))+x) := by congr 1 <;> omega
      _ = _ := gap_translate _ _ _
  simp [pattern,h1,h2,h3,h4]

/-- If every feasible relative placement of two lengths in a width-H
    interval hits zero or the forbidden mask, no such pair of matching
    edges can occupy that interval. This is strictly more structured than
    requiring at least four available slots. -/
theorem mask_cover_excludes_pair {A L R B : List Nat} {N H x y u v : Nat}
    (hS : SumUnique A) (hB : ∀ z ∈ B, z ∈ A)
    (hm : Matching L R B N) (e : Edge L R B N x y)
    (f : Edge L R B N u v) (hxy : x < y) (huv : u < v) (hxu : x < u)
    (_hy : y ≤ x+H) (hv : v ≤ x+H)
    (cover : ∀ s : Nat, 0 < s → s+(v-u) ≤ H →
      ∃ d ∈ pattern (y-x) (v-u) s, d = 0 ∨ Mask A L R B N d) :
    False := by
  obtain ⟨d,hd,hbad⟩ := cover (u-x) (by omega) (by omega)
  rw [pattern_slots hxy huv hxu] at hd
  have hall : ∀ i j : Bool, let p := pick x y i; let q := pick u v j;
      0 < gap p q ∧ ¬ Mask A L R B N (gap p q) := by
    intro i j
    have hn := cross_picks_ne hm e f hxy huv hxu i j
    refine ⟨?_, all_slot_avoids_mask hS hB hm e f hxy huv hxu i j⟩
    unfold gap
    split <;> omega
  simp at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact hbad.elim (fun h => by have hh := (hall false false).1; change 0 < gap x u at hh; omega)
      (hall false false).2
  · exact hbad.elim (fun h => by have hh := (hall false true).1; change 0 < gap x v at hh; omega)
      (hall false true).2
  · exact hbad.elim (fun h => by have hh := (hall true false).1; change 0 < gap y u at hh; omega)
      (hall true false).2
  · exact hbad.elim (fun h => by have hh := (hall true true).1; change 0 < gap y v at hh; omega)
      (hall true true).2

/-- A cover of only separated placements forces nesting/interleaving. -/
theorem separation_mask_cover {A L R B : List Nat} {N H x y u v : Nat}
    (hS : SumUnique A) (hB : ∀ z ∈ B, z ∈ A)
    (hm : Matching L R B N) (e : Edge L R B N x y)
    (f : Edge L R B N u v) (hxy : x < y) (huv : u < v)
    (hv : v ≤ x+H)
    (cover : ∀ t : Nat, 0 < t → t+(y-x)+(v-u) ≤ H →
      Mask A L R B N t ∨ Mask A L R B N (t+(y-x)) ∨
        Mask A L R B N (t+(v-u)) ∨ Mask A L R B N (t+(y-x)+(v-u))) :
    u ≤ y := by
  by_cases h : u ≤ y
  · exact h
  · exfalso
    have hyu : y < u := by omega
    obtain ⟨_,h1,h2,h3,h4⟩ := rectangle_mask hS hB hm e f hxy hyu huv
    have hc := cover (u-y) (by omega) (by omega)
    exact hc.elim h1 (fun hc => hc.elim h2 (fun hc => hc.elim h3 h4))

#print axioms pattern_slots
#print axioms mask_cover_excludes_pair
#print axioms separation_mask_cover
end Rectangle
end OwnedOverlap
