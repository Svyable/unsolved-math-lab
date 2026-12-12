import Lean

set_option warningAsError true

namespace SidonRoleCut

def Sidon (A : Int → Prop) : Prop :=
  ∀ a b c d, A a → A b → A c → A d → a+b=c+d →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

structure Conflict where
  parent : Int
  left : Int
  right : Int
  deriving DecidableEq, Repr

def Conflict.Valid (A : Int → Prop) (x : Int) (c : Conflict) : Prop :=
  A c.parent ∧ A c.left ∧ A c.right ∧ c.left ≤ c.right ∧
  x+c.parent=c.left+c.right ∧ c.parent ≠ c.left ∧ c.parent ≠ c.right

def Conflict.Child (c : Conflict) (v : Int) : Prop :=
  v=c.left ∨ v=c.right

def Conflict.Support (c : Conflict) (v : Int) : Prop :=
  v=c.parent ∨ c.Child v

def Hits (D : List Int) (cs : List Conflict) : Prop :=
  ∀ c ∈ cs, ∃ v ∈ D, c.Support v

def RoleSeparated (cs : List Conflict) : Prop :=
  ∀ c ∈ cs, ∀ d ∈ cs, ¬ d.Child c.parent

theorem same_parent {A : Int → Prop} {x : Int} {c d : Conflict}
    (hs : Sidon A) (hc : c.Valid A x) (hd : d.Valid A x)
    (hp : c.parent=d.parent) : c=d := by
  obtain ⟨cp,cl,cr,co,ce,_,_⟩ := hc
  obtain ⟨dp,dl,dr,doo,de,_,_⟩ := hd
  have h := hs c.left c.right d.left d.right cl cr dl dr (by omega)
  cases c with
  | mk a b e =>
    cases d with
    | mk f g j =>
      change a=f at hp
      change b≤e at co
      change g≤j at doo
      change (b=g ∧ e=j) ∨ (b=j ∧ e=g) at h
      have hbg : b=g := by rcases h with h | h <;> omega
      have hej : e=j := by rcases h with h | h <;> omega
      cases hp
      cases hbg
      cases hej
      rfl

theorem same_child {A : Int → Prop} {x v : Int} {c d : Conflict}
    (hs : Sidon A) (hc : c.Valid A x) (hd : d.Valid A x)
    (hcv : c.Child v) (hdv : d.Child v) : c=d := by
  obtain ⟨cp,cl,cr,co,ce,cnl,cnr⟩ := hc
  obtain ⟨dp,dl,dr,doo,de,dnl,dnr⟩ := hd
  apply same_parent hs ⟨cp,cl,cr,co,ce,cnl,cnr⟩ ⟨dp,dl,dr,doo,de,dnl,dnr⟩
  rcases hcv with hcl | hcr <;> rcases hdv with hdl | hdr
  · rcases hs c.parent d.right d.parent c.right cp dr dp cr (by omega) with h | h
    · exact h.1
    · exact False.elim (cnr h.1)
  · rcases hs c.parent d.left d.parent c.right cp dl dp cr (by omega) with h | h
    · exact h.1
    · exact False.elim (cnr h.1)
  · rcases hs c.parent d.right d.parent c.left cp dr dp cl (by omega) with h | h
    · exact h.1
    · exact False.elim (cnl h.1)
  · rcases hs c.parent d.left d.parent c.left cp dl dp cl (by omega) with h | h
    · exact h.1
    · exact False.elim (cnl h.1)

theorem overlap_cross {A : Int → Prop} {x v : Int} {c d : Conflict}
    (hs : Sidon A) (hc : c.Valid A x) (hd : d.Valid A x) (hne : c≠d)
    (hcv : c.Support v) (hdv : d.Support v) :
    (v=c.parent ∧ d.Child v) ∨ (v=d.parent ∧ c.Child v) := by
  rcases hcv with hcp | hcc <;> rcases hdv with hdp | hdc
  · exact False.elim (hne (same_parent hs hc hd (hcp.symm.trans hdp)))
  · exact Or.inl ⟨hcp,hdc⟩
  · exact Or.inr ⟨hdp,hcc⟩
  · exact False.elim (hne (same_child hs hc hd hcc hdc))

theorem mutual_overlap_reflected {A : Int → Prop} {x : Int} {c d : Conflict}
    (hc : c.Valid A x) (hd : d.Valid A x)
    (hcd : d.Child c.parent) (hdc : c.Child d.parent) :
    ∃ u v, A u ∧ A v ∧ u+v=2*x := by
  obtain ⟨_,cl,cr,_,ce,_,_⟩ := hc
  obtain ⟨_,dl,dr,_,de,_,_⟩ := hd
  rcases hcd with h1 | h1 <;> rcases hdc with h2 | h2
  · exact ⟨c.right,d.right,cr,dr,by omega⟩
  · exact ⟨c.left,d.right,cl,dr,by omega⟩
  · exact ⟨c.right,d.left,cr,dl,by omega⟩
  · exact ⟨c.left,d.left,cl,dl,by omega⟩

private theorem length_le_of_disjoint_hits (cs : List Conflict) (D : List Int)
    (hdis : cs.Pairwise (fun c d => ∀ v, c.Support v → ¬ d.Support v))
    (hh : Hits D cs) : cs.length ≤ D.length := by
  induction cs generalizing D with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hdis
    obtain ⟨v,hv,hcv⟩ := hh c (by simp)
    have ht : Hits (D.erase v) cs := by
      intro d hd
      obtain ⟨w,hw,hdw⟩ := hh d (List.mem_cons_of_mem _ hd)
      have hwv : w≠v := by
        intro he
        subst w
        exact hhead d hd v hcv hdw
      exact ⟨w,(List.mem_erase_of_ne hwv).mpr hw,hdw⟩
    have hlen := ih (D.erase v) htail ht
    rw [List.length_erase_of_mem hv] at hlen
    have hpos : 0 < D.length := by
      cases D with
      | nil => simp at hv
      | cons => simp
    simp only [List.length_cons]
    omega

theorem role_cut_lower {A : Int → Prop} {x : Int} {cs : List Conflict}
    (hs : Sidon A) (hn : cs.Nodup) (hv : ∀ c ∈ cs, c.Valid A x)
    (hr : RoleSeparated cs) (D : List Int) (hh : Hits D cs) :
    cs.length ≤ D.length := by
  apply length_le_of_disjoint_hits cs D _ hh
  induction cs with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨hcnot,hnTail⟩ := List.nodup_cons.mp hn
    apply List.pairwise_cons.mpr
    refine ⟨?_,?_⟩
    · intro d hd v hc hdv
      have hcm : c ∈ c::cs := by simp
      have hdm := List.mem_cons_of_mem c hd
      have hne : c≠d := by intro he; exact hcnot (he.symm ▸ hd)
      rcases overlap_cross hs (hv c hcm) (hv d hdm) hne hc hdv with ⟨he,hh2⟩ | ⟨he,hh2⟩
      · exact hr c hcm d hdm (he ▸ hh2)
      · exact hr d hdm c hcm (he ▸ hh2)
    · apply ih hnTail
      · intro d hd
        exact hv d (List.mem_cons_of_mem c hd)
      · intro d hd e he
        exact hr d (List.mem_cons_of_mem c hd) e (List.mem_cons_of_mem c he)
      · intro d hd
        exact hh d (List.mem_cons_of_mem c hd)

theorem parent_cover (cs : List Conflict) :
    Hits (cs.map Conflict.parent) cs ∧ (cs.map Conflict.parent).length=cs.length := by
  refine ⟨?_,by simp⟩
  intro c hc
  exact ⟨c.parent,List.mem_map.mpr ⟨c,hc,rfl⟩,Or.inl rfl⟩

theorem cross_role_saves {A : Int → Prop} {x : Int} {cs : List Conflict}
    (hv : ∀ c ∈ cs, c.Valid A x)
    {c d : Conflict} (hc : c ∈ cs) (hd : d ∈ cs) (hcd : d.Child c.parent) :
    ∃ D : List Int, Hits D cs ∧ D.length+1=cs.length := by
  have hne : c≠d := by
    intro he
    subst d
    rcases hcd with h | h
    · exact (hv c hc).2.2.2.2.2.1 h
    · exact (hv c hc).2.2.2.2.2.2 h
  let D := (cs.erase d).map Conflict.parent
  refine ⟨D,?_,?_⟩
  · intro e he
    by_cases hed : e=d
    · subst e
      exact ⟨c.parent,List.mem_map.mpr ⟨c,(List.mem_erase_of_ne hne).mpr hc,rfl⟩,Or.inr hcd⟩
    · exact ⟨e.parent,List.mem_map.mpr ⟨e,(List.mem_erase_of_ne hed).mpr he,rfl⟩,Or.inl rfl⟩
  · dsimp [D]
    rw [List.length_map, List.length_erase_of_mem hd]
    have hp : 0 < cs.length := by
      cases cs with
      | nil => simp at hd
      | cons => simp
    omega

theorem full_cost_iff_role_separated {A : Int → Prop} {x : Int} {cs : List Conflict}
    (hs : Sidon A) (hn : cs.Nodup) (hv : ∀ c ∈ cs, c.Valid A x) :
    (∀ D : List Int, Hits D cs → cs.length ≤ D.length) ↔ RoleSeparated cs := by
  constructor
  · intro h c hc d hd hcd
    obtain ⟨D,hh,hlen⟩ := cross_role_saves hv hc hd hcd
    have := h D hh
    omega
  · intro h D hh
    exact role_cut_lower hs hn hv h D hh

theorem regional_cut {A P C : Int → Prop} {x : Int} {cs : List Conflict}
    (hs : Sidon A) (hn : cs.Nodup) (hv : ∀ c ∈ cs, c.Valid A x)
    (hdis : ∀ z, P z → ¬ C z)
    (hP : ∀ c ∈ cs, P c.parent)
    (hC : ∀ c ∈ cs, C c.left ∧ C c.right)
    (D : List Int) (hh : Hits D cs) : cs.length ≤ D.length := by
  apply role_cut_lower hs hn hv _ D hh
  intro c hc d hd h
  rcases h with he | he
  · exact hdis c.parent (hP c hc) (he.symm ▸ (hC d hd).1)
  · exact hdis c.parent (hP c hc) (he.symm ▸ (hC d hd).2)

#print axioms same_parent
#print axioms same_child
#print axioms overlap_cross
#print axioms mutual_overlap_reflected
#print axioms role_cut_lower
#print axioms parent_cover
#print axioms cross_role_saves
#print axioms full_cost_iff_role_separated
#print axioms regional_cut


/-- A repair is the actual integer Sidon property after deleting D and inserting x. -/
def Repair (A : Int → Prop) (x : Int) (D : List Int) : Prop :=
  Sidon (fun z => z=x ∨ (A z ∧ z ∉ D))

theorem repair_hits {A : Int → Prop} {x : Int} {D : List Int}
    (hx : ¬ A x) (hR : Repair A x D) {c : Conflict} (hc : c.Valid A x) :
    ∃ v ∈ D, c.Support v := by
  obtain ⟨cp,cl,cr,_,ce,_,_⟩ := hc
  by_cases hp : c.parent ∈ D
  · exact ⟨c.parent,hp,Or.inl rfl⟩
  by_cases hl : c.left ∈ D
  · exact ⟨c.left,hl,Or.inr (Or.inl rfl)⟩
  by_cases hr : c.right ∈ D
  · exact ⟨c.right,hr,Or.inr (Or.inr rfl)⟩
  have h := hR x c.parent c.left c.right (Or.inl rfl)
    (Or.inr ⟨cp,hp⟩) (Or.inr ⟨cl,hl⟩) (Or.inr ⟨cr,hr⟩) ce
  rcases h with h | h
  · exact False.elim (hx (h.1.symm ▸ cl))
  · exact False.elim (hx (h.1.symm ▸ cr))

theorem reflected_unique {A : Int → Prop} {x u v r s : Int}
    (hs : Sidon A) (hu : A u) (hv : A v) (hr : A r) (hss : A s)
    (h1 : u+v=2*x) (h2 : r+s=2*x) :
    (u=r ∧ v=s) ∨ (u=s ∧ v=r) :=
  hs u v r s hu hv hr hss (h1.trans h2.symm)

/-- The ordinary plus reflected obstruction is exact, not merely necessary. -/
theorem repair_iff {A : Int → Prop} {x : Int} {D : List Int}
    (hs : Sidon A) (hx : ¬ A x) :
    Repair A x D ↔
      (∀ c : Conflict, c.Valid A x → ∃ v ∈ D, c.Support v) ∧
      (∀ u v : Int, A u → A v → u+v=2*x → u ∈ D ∨ v ∈ D) := by
  constructor
  · intro hR
    refine ⟨fun c hc => repair_hits hx hR hc,?_⟩
    intro u v hu hv he
    by_cases hU : u ∈ D
    · exact Or.inl hU
    by_cases hV : v ∈ D
    · exact Or.inr hV
    have h := hR x x u v (Or.inl rfl) (Or.inl rfl)
      (Or.inr ⟨hu,hU⟩) (Or.inr ⟨hv,hV⟩) (by omega)
    rcases h with h | h
    · exact False.elim (hx (h.1.symm ▸ hu))
    · exact False.elim (hx (h.1.symm ▸ hv))
  · rintro ⟨hC,hF⟩
    have hOrd : ∀ a b c : Int,
        (A a ∧ a ∉ D) → (A b ∧ b ∉ D) → (A c ∧ c ∉ D) →
        x+a=b+c → False := by
      intro a b c ha hb hc he
      have hab : a≠b := by
        intro h
        have hxc : x=c := by omega
        exact hx (hxc.symm ▸ hc.1)
      have hac : a≠c := by
        intro h
        have hxb : x=b := by omega
        exact hx (hxb.symm ▸ hb.1)
      by_cases hbc : b≤c
      · let t : Conflict := ⟨a,b,c⟩
        obtain ⟨v,hv,hvt⟩ := hC t ⟨ha.1,hb.1,hc.1,hbc,he,hab,hac⟩
        rcases hvt with h | (h | h)
        · rw [h] at hv; exact ha.2 hv
        · rw [h] at hv; exact hb.2 hv
        · rw [h] at hv; exact hc.2 hv
      · let t : Conflict := ⟨a,c,b⟩
        have hcb : c≤b := by omega
        have he' : x+a=c+b := by omega
        obtain ⟨v,hv,hvt⟩ := hC t ⟨ha.1,hc.1,hb.1,hcb,he',hac,hab⟩
        rcases hvt with h | (h | h)
        · rw [h] at hv; exact ha.2 hv
        · rw [h] at hv; exact hc.2 hv
        · rw [h] at hv; exact hb.2 hv
    have hRef : ∀ a b : Int, (A a ∧ a ∉ D) → (A b ∧ b ∉ D) →
        a+b=2*x → False := by
      intro a b ha hb he
      rcases hF a b ha.1 hb.1 he with h | h
      · exact ha.2 h
      · exact hb.2 h
    intro a b c d ha hb hc hd he
    rcases ha with rfl | ha <;> rcases hb with rfl | hb <;>
      rcases hc with rfl | hc <;> rcases hd with rfl | hd
    all_goals first
      | omega
      | exact hs _ _ _ _ ha.1 hb.1 hc.1 hd.1 he
      | exact False.elim (hOrd _ _ _ hb hc hd he)
      | exact False.elim (hOrd _ _ _ ha hc hd (by omega))
      | exact False.elim (hOrd _ _ _ hd ha hb (by omega))
      | exact False.elim (hOrd _ _ _ hc ha hb (by omega))
      | exact False.elim (hRef _ _ hc hd (by omega))
      | exact False.elim (hRef _ _ ha hb (by omega))

/-- Every repair pays the localized role-cut bill, regardless of the other conflicts. -/
theorem localized_repair_lower {A : Int → Prop} {x : Int} {cs : List Conflict}
    (hs : Sidon A) (hx : ¬ A x) (hn : cs.Nodup) (hv : ∀ c ∈ cs, c.Valid A x)
    (hr : RoleSeparated cs) {D : List Int} (hR : Repair A x D) :
    cs.length ≤ D.length :=
  role_cut_lower hs hn hv hr D (fun c hc => repair_hits hx hR (hv c hc))

#print axioms repair_hits
#print axioms reflected_unique
#print axioms repair_iff
#print axioms localized_repair_lower

/-- Four-point genuine integer Sidon triangle in the ordinary overlap graph. -/
def triangleSet : List Int := [0,2,3,7]

def triangleConflicts : List Conflict :=
  [⟨0,2,2⟩,⟨2,3,3⟩,⟨3,0,7⟩]

theorem triangle_sidon : Sidon (fun z => z ∈ triangleSet) := by
  have h : ∀ i j k l : Fin triangleSet.length,
      triangleSet.get i + triangleSet.get j = triangleSet.get k + triangleSet.get l →
      (triangleSet.get i = triangleSet.get k ∧ triangleSet.get j = triangleSet.get l) ∨
      (triangleSet.get i = triangleSet.get l ∧ triangleSet.get j = triangleSet.get k) := by
    decide
  intro a b c d ha hb hc hd he
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ha
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hb
  obtain ⟨k,hk⟩ := List.mem_iff_get.mp hc
  obtain ⟨l,hl⟩ := List.mem_iff_get.mp hd
  rw [← hi,← hj,← hk,← hl] at he ⊢
  exact h i j k l he

theorem triangle_valid :
    ∀ c ∈ triangleConflicts, c.Valid (fun z => z ∈ triangleSet) 4 := by
  intro c hc
  simp [triangleConflicts] at hc
  rcases hc with h | h | h <;> subst c <;> simp [Conflict.Valid,triangleSet]

theorem triangle_no_reflection :
    ∀ u v : Int, u ∈ triangleSet → v ∈ triangleSet → u+v ≠ 2*4 := by
  have h : ∀ i j : Fin triangleSet.length,
      triangleSet.get i + triangleSet.get j ≠ 2*4 := by decide
  intro u v hu hv
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hu
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hv
  rw [← hi,← hj]
  exact h i j

theorem triangle_edges :
    (Conflict.mk 0 2 2).Child 2 ∧
    (Conflict.mk 2 3 3).Child 3 ∧
    (Conflict.mk 3 0 7).Child 0 ∧
    4 ∉ triangleSet := by
  simp [Conflict.Child,triangleSet]

#print axioms triangle_sidon
#print axioms triangle_valid
#print axioms triangle_no_reflection
#print axioms triangle_edges
end SidonRoleCut
