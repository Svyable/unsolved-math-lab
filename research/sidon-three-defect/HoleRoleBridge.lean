import RoleCut

set_option warningAsError true

namespace SidonRoleCut

/-- Signed differences and ordinary sums use the same original set. -/
def Diff (A : Int → Prop) (d : Int) : Prop :=
  ∃ u v, A u ∧ A v ∧ u-v=d

def Sum (A : Int → Prop) (s : Int) : Prop :=
  ∃ u v, A u ∧ A v ∧ u+v=s

def Protected (A : Int → Prop) (x a : Int) : Prop :=
  A a ∧ ¬ Diff A (x-a) ∧ Sum A (x+a)

/-- The signed difference convention is symmetric, including at zero. -/
theorem diff_neg_iff {A : Int → Prop} {d : Int} :
    Diff A (-d) ↔ Diff A d := by
  constructor <;> rintro ⟨u,v,hu,hv,he⟩ <;>
    exact ⟨v,u,hv,hu,by omega⟩

/-- Occupied differences are exactly the points in the summand role.
No Sidon assumption is needed for existence. -/
theorem child_iff_diff {A : Int → Prop} {x a : Int}
    (hx : ¬ A x) (ha : A a) :
    (∃ c : Conflict, c.Valid A x ∧ c.Child a) ↔ Diff A (x-a) := by
  constructor
  · rintro ⟨c,hc,hch⟩
    obtain ⟨hp,hl,hr,_,he,_,_⟩ := hc
    rcases hch with h | h
    · exact ⟨c.right,c.parent,hr,hp,by omega⟩
    · exact ⟨c.left,c.parent,hl,hp,by omega⟩
  · rintro ⟨u,v,hu,hv,he⟩
    have hva : v≠a := by
      intro h
      have hxu : x=u := by omega
      exact hx (hxu.symm ▸ hu)
    have hvu : v≠u := by
      intro h
      have hxa : x=a := by omega
      exact hx (hxa.symm ▸ ha)
    by_cases hau : a≤u
    · exact ⟨⟨v,a,u⟩,⟨hv,ha,hu,hau,by change x+v=a+u; omega,hva,hvu⟩,Or.inl rfl⟩
    · exact ⟨⟨v,u,a⟩,⟨hv,hu,ha,by change u≤a; omega,by change x+v=u+a; omega,hvu,hva⟩,Or.inr rfl⟩

/-- Occupied sums are exactly the points in the parent role. -/
theorem parent_iff_sum {A : Int → Prop} {x a : Int}
    (hx : ¬ A x) (ha : A a) :
    (∃ c : Conflict, c.Valid A x ∧ c.parent=a) ↔ Sum A (x+a) := by
  constructor
  · rintro ⟨c,hc,hp⟩
    exact ⟨c.left,c.right,hc.2.1,hc.2.2.1,by have := hc.2.2.2.2.1; omega⟩
  · rintro ⟨u,v,hu,hv,he⟩
    have hau : a≠u := by
      intro h
      have h' : x=v := by omega
      exact hx (h'.symm ▸ hv)
    have hav : a≠v := by
      intro h
      have h' : x=u := by omega
      exact hx (h'.symm ▸ hu)
    by_cases huv : u≤v
    · exact ⟨⟨a,u,v⟩,⟨ha,hu,hv,huv,by change x+a=u+v; omega,hau,hav⟩,rfl⟩
    · exact ⟨⟨a,v,u⟩,⟨ha,hv,hu,by change v≤u; omega,by change x+a=v+u; omega,hav,hau⟩,rfl⟩

/-- A nonzero difference has a unique ordered representation in a Sidon set. -/
theorem diff_repr_unique {A : Int → Prop} (hs : Sidon A)
    {u v r s : Int} (hu : A u) (hv : A v) (hr : A r) (hss : A s)
    (he : u-v=r-s) (hne : u≠v) : u=r ∧ v=s := by
  rcases hs u s r v hu hss hr hv (by omega) with h | h
  · exact ⟨h.1,h.2.symm⟩
  · exact False.elim (hne h.1)

/-- All cross-role conflicts at x are detected by the joint, anchored
sum/difference indicator, not by the unanchored lag histogram. -/
theorem cross_role_iff_joint {A : Int → Prop} {x a : Int}
    (hx : ¬ A x) (ha : A a) :
    (∃ c d : Conflict, c.Valid A x ∧ d.Valid A x ∧
      c.parent=a ∧ d.Child a ∧ c≠d) ↔
      Sum A (x+a) ∧ Diff A (x-a) := by
  constructor
  · rintro ⟨c,d,hc,hd,hp,hch,_⟩
    exact ⟨(parent_iff_sum hx ha).mp ⟨c,hc,hp⟩,
      (child_iff_diff hx ha).mp ⟨d,hd,hch⟩⟩
  · rintro ⟨hS,hD⟩
    obtain ⟨c,hc,hp⟩ := (parent_iff_sum hx ha).mpr hS
    obtain ⟨d,hd,hch⟩ := (child_iff_diff hx ha).mpr hD
    refine ⟨c,d,hc,hd,hp,hch,?_⟩
    intro he
    subst d
    rcases hch with h | h
    · exact hc.2.2.2.2.2.1 (hp.trans h)
    · exact hc.2.2.2.2.2.2 (hp.trans h)

/-- Protected anchors are precisely parents absent from the entire child set. -/
theorem protected_iff {A : Int → Prop} {x a : Int} (hx : ¬ A x) :
    Protected A x a ↔
      (∃ c : Conflict, c.Valid A x ∧ c.parent=a) ∧
      (∀ d : Conflict, d.Valid A x → ¬ d.Child a) := by
  constructor
  · rintro ⟨ha,hd,hs⟩
    exact ⟨(parent_iff_sum hx ha).mpr hs,
      fun d hv hc => hd ((child_iff_diff hx ha).mp ⟨d,hv,hc⟩)⟩
  · rintro ⟨⟨c,hc,hp⟩,hno⟩
    have ha : A a := hp ▸ hc.1
    exact ⟨ha,fun h => by
      obtain ⟨d,hd,hch⟩ := (child_iff_diff hx ha).mpr h
      exact hno d hd hch,
      (parent_iff_sum hx ha).mp ⟨c,hc,hp⟩⟩

/-- Construct the localized conflict collection from actual protected anchors.
The list of anchors is carried through exactly, with no arbitrary assignment. -/
theorem lift_protected_list {A : Int → Prop} {x : Int} (hx : ¬ A x) :
    ∀ L : List Int, L.Nodup → (∀ a ∈ L, Protected A x a) →
      ∃ cs : List Conflict, cs.Nodup ∧
        cs.map Conflict.parent=L ∧
        (∀ c ∈ cs, c.Valid A x) ∧ RoleSeparated cs := by
  intro L
  induction L with
  | nil =>
    intro _ _
    exact ⟨[],by simp,by simp,by simp,by intro c hc; simp at hc⟩
  | cons a L ih =>
    intro hn hP
    obtain ⟨hnot,hnL⟩ := List.nodup_cons.mp hn
    obtain ⟨cs,hncs,hmap,hV,hR⟩ := ih hnL
      (fun z hz => hP z (List.mem_cons_of_mem _ hz))
    obtain ⟨⟨c,hc,hpc⟩,hno⟩ := (protected_iff hx).mp (hP a (by simp))
    refine ⟨c::cs,?_,?_,?_,?_⟩
    · apply List.nodup_cons.mpr
      refine ⟨?_,hncs⟩
      intro hmem
      apply hnot
      rw [← hmap,← hpc]
      exact List.mem_map.mpr ⟨c,hmem,rfl⟩
    · simp only [List.map_cons,hpc,hmap]
    · intro d hd
      rcases List.mem_cons.mp hd with he | he
      · exact he.symm ▸ hc
      · exact hV d he
    · intro d hd e he
      have hparent : d.parent ∈ a::L := by
        have hh : d.parent ∈ (c::cs).map Conflict.parent :=
          List.mem_map.mpr ⟨d,hd,rfl⟩
        simpa only [List.map_cons,hpc,hmap] using hh
      have hprotected := (protected_iff hx).mp (hP d.parent hparent)
      apply hprotected.2 e
      rcases List.mem_cons.mp he with h | h
      · exact h.symm ▸ hc
      · exact hV e h

/-- Direct bridge from the actual joint hole/sum profile to deletion cost.
There is no assumed role-separation or matching hypothesis. -/
theorem protected_repair_lower {A : Int → Prop} {x : Int} (hs : Sidon A)
    (hx : ¬ A x) (L : List Int) (hn : L.Nodup)
    (hP : ∀ a ∈ L, Protected A x a) {D : List Int} (hR : Repair A x D) :
    L.length ≤ D.length := by
  obtain ⟨cs,hcs,hmap,hv,hr⟩ := lift_protected_list hx L hn hP
  have hh := localized_repair_lower hs hx hcs hv hr hR
  rw [← hmap,List.length_map]
  exact hh

/-- The lag d must be a genuine hole of the original difference set.
Adding it to an anchor gives a point outside A, without a stability premise. -/
theorem hole_insert_outside {A : Int → Prop} {a d : Int}
    (ha : A a) (hd : ¬ Diff A d) : ¬ A (a+d) := by
  intro h
  exact hd ⟨a+d,a,h,ha,by omega⟩

/-- For the designated anchor of a missing lag, the actual sum test is exact. -/
theorem hole_anchor_iff_sum {A : Int → Prop} {a d : Int}
    (ha : A a) (hd : ¬ Diff A d) :
    Protected A (a+d) a ↔ Sum A (2*a+d) := by
  have he : a+d-a=d := by omega
  have hs : a+d+a=2*a+d := by omega
  simp only [Protected,he,hs,ha,hd,true_and,not_false_eq_true]

/-- A missing lag is not sufficient: the sum-side condition is real. -/
theorem hole_not_enough :
    ¬ Diff (fun z : Int => z=0 ∨ z=1 ∨ z=4) 7 ∧
    ¬ Sum (fun z : Int => z=0 ∨ z=1 ∨ z=4) 7 := by
  constructor
  · rintro ⟨u,v,hu,hv,he⟩
    rcases hu with h|h|h <;> rcases hv with j|j|j <;> omega
  · rintro ⟨u,v,hu,hv,he⟩
    rcases hu with h|h|h <;> rcases hv with j|j|j <;> omega

/-- Positive control: the two protected parents at x=2 in {0,1,5,8}. -/
theorem two_protected_control :
    Protected (fun z : Int => z=0 ∨ z=1 ∨ z=5 ∨ z=8) 2 0 ∧
    Protected (fun z : Int => z=0 ∨ z=1 ∨ z=5 ∨ z=8) 2 8 := by
  constructor
  · refine ⟨by omega,?_,⟨1,1,by omega,by omega,by omega⟩⟩
    rintro ⟨u,v,hu,hv,he⟩
    rcases hu with h|h|h|h <;> rcases hv with j|j|j|j <;> omega
  · refine ⟨by omega,?_,⟨5,5,by omega,by omega,by omega⟩⟩
    rintro ⟨u,v,hu,hv,he⟩
    rcases hu with h|h|h|h <;> rcases hv with j|j|j|j <;> omega

#print axioms diff_neg_iff
#print axioms child_iff_diff
#print axioms parent_iff_sum
#print axioms diff_repr_unique
#print axioms cross_role_iff_joint
#print axioms protected_iff
#print axioms lift_protected_list
#print axioms protected_repair_lower
#print axioms hole_insert_outside
#print axioms hole_anchor_iff_sum
#print axioms hole_not_enough
#print axioms two_protected_control


/-- With a complete conflict list the absence of overlaps is exactly the
absence of anchored simultaneous sum/difference occupancy. -/
theorem complete_role_sep_iff_joint_empty {A : Int → Prop} {x : Int}
    (hx : ¬ A x) (cs : List Conflict)
    (hv : ∀ c, c ∈ cs ↔ c.Valid A x) :
    RoleSeparated cs ↔ ∀ a, A a → Sum A (x+a) → ¬ Diff A (x-a) := by
  constructor
  · intro h a ha hs hd
    obtain ⟨c,d,hc,hdd,hp,hch,_⟩ :=
      (cross_role_iff_joint hx ha).mpr ⟨hs,hd⟩
    exact h c ((hv c).mpr hc) d ((hv d).mpr hdd) (hp.symm ▸ hch)
  · intro h c hc d hd hch
    have hcv := (hv c).mp hc
    have hdv := (hv d).mp hd
    exact h c.parent hcv.1 ((parent_iff_sum hx hcv.1).mp ⟨c,hcv,rfl⟩)
      ((child_iff_diff hx hcv.1).mp ⟨d,hdv,hch⟩)

/-- A point absent from the difference set can never pay the child side
of even an unlocalized ordinary conflict. -/
theorem missing_lag_never_child {A : Int → Prop} {a d : Int}
    (ha : A a) (hd : ¬ Diff A d) (c : Conflict)
    (hc : c.Valid A (a+d)) : ¬ c.Child a := by
  intro h
  have hx := hole_insert_outside ha hd
  have hDiff := (child_iff_diff hx ha).mp ⟨c,hc,h⟩
  exact hd (by simpa only [show a+d-a=d by omega] using hDiff)

/-- The same anchored sum/difference predicates can be checked by finite
ordered-pair enumeration, with no oracle for the occupied spectra. -/
def spectrum (op : Int → Int → Int) (A : List Int) : List Int :=
  A.flatMap (fun a => A.map (op a))

theorem mem_spectrum {A : List Int} {op : Int → Int → Int} {s : Int} :
    s ∈ spectrum op A ↔ ∃ u v, u ∈ A ∧ v ∈ A ∧ op u v=s := by
  simp only [spectrum,List.mem_flatMap,List.mem_map]
  constructor
  · rintro ⟨u,hu,v,hv,he⟩
    exact ⟨u,v,hu,hv,he⟩
  · rintro ⟨u,v,hu,hv,he⟩
    exact ⟨u,hu,v,hv,he⟩

def homoA : List Int := [0,1,4,10,12,17]
def homoB : List Int := [0,1,8,11,13,17]

theorem finite_sidon_of_index (A : List Int)
    (h : ∀ i j k l : Fin A.length,
      A.get i + A.get j = A.get k + A.get l →
      (A.get i = A.get k ∧ A.get j = A.get l) ∨
      (A.get i = A.get l ∧ A.get j = A.get k)) :
    Sidon (fun z => z ∈ A) := by
  intro a b c d ha hb hc hd he
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hb
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp hc
  obtain ⟨l,hl⟩ := List.mem_iff_get.mp hd
  rw [← hi,← hj,← hk,← hl] at he ⊢
  exact h i j k l he

theorem homometric_sidon :
    Sidon (fun z => z ∈ homoA) ∧ Sidon (fun z => z ∈ homoB) := by
  exact ⟨finite_sidon_of_index _ (by decide),finite_sidon_of_index _ (by decide)⟩

/-- Genuine homometric integer Sidon sets, not relaxed histograms. -/
theorem homometric_diff :
    ∀ d, Diff (fun z => z ∈ homoA) d ↔ Diff (fun z => z ∈ homoB) d := by
  have hAB : (spectrum (·-·) homoA).all
      (fun d => (spectrum (·-·) homoB).contains d) = true := by decide
  have hBA : (spectrum (·-·) homoB).all
      (fun d => (spectrum (·-·) homoA).contains d) = true := by decide
  intro d
  change (∃ u v, u ∈ homoA ∧ v ∈ homoA ∧ u-v=d) ↔
    (∃ u v, u ∈ homoB ∧ v ∈ homoB ∧ u-v=d)
  rw [← mem_spectrum (op:=(·-·)),← mem_spectrum (op:=(·-·))]
  constructor
  · intro h
    have hh := List.all_eq_true.mp hAB d h
    exact List.contains_iff_mem.mp hh
  · intro h
    have hh := List.all_eq_true.mp hBA d h
    exact List.contains_iff_mem.mp hh

/-- Even the same anchor, same insertion point, same difference set and
same genuine Sidon property do not determine the protected-parent profile. -/
theorem homometric_protected_falsifier :
    2 ∉ homoA ∧ 2 ∉ homoB ∧ 17 ∈ homoA ∧ 17 ∈ homoB ∧
    ¬ Protected (fun z => z ∈ homoA) 2 17 ∧
    Protected (fun z => z ∈ homoB) 2 17 := by
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩
  · intro hp
    have h := (mem_spectrum (op:=(·+·)) (A:=homoA) (s:=19)).mpr hp.2.2
    exact (by decide : 19 ∉ spectrum (·+·) homoA) h
  · refine ⟨by decide,?_,⟨8,11,by decide,by decide,by decide⟩⟩
    intro hd
    obtain ⟨u,v,hu,hv,he⟩ := hd
    have h := (mem_spectrum (op:=(·-·)) (A:=homoB) (s:=-15)).mpr ⟨u,v,hu,hv,by omega⟩
    exact (by decide : -15 ∉ spectrum (·-·) homoB) h

#print axioms complete_role_sep_iff_joint_empty
#print axioms missing_lag_never_child
#print axioms mem_spectrum
#print axioms finite_sidon_of_index
#print axioms homometric_sidon
#print axioms homometric_diff
#print axioms homometric_protected_falsifier
end SidonRoleCut
