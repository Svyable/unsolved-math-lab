import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import MultiCorner

set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Erdos650SaturationBridge
open Finset Erdos650MultiCorner

/-- Two eight-cell inventories are forced to be full by the actual
single/multiple row partition, not by an assumption of surjectivity. -/
theorem saturated_counts {α : Type} [DecidableEq α]
    (S P Q C : Finset α) (hs : S.card = 13) (hc : C.card = 10)
    (hsub : C ⊆ S) (hunion : P ∪ Q = S) (hinter : P ∩ Q = S \ C)
    (hp : P.card ≤ 8) (hq : Q.card ≤ 8) :
    P.card = 8 ∧ Q.card = 8 := by
  have h := card_union_add_card_inter P Q
  rw [hunion,hinter,card_sdiff_of_subset hsub,hs,hc] at h
  omega

/-- A saturated actual crossing map is onto its rectangle. -/
theorem rectangle_full {α β γ : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (S : Finset α) (L : Finset β) (M : Finset γ)
    (f : α → β × γ) (hmap : ∀ a ∈ S, f a ∈ L ×ˢ M)
    (hinj : Set.InjOn f (S : Set α)) (hcard : S.card = L.card*M.card) :
    S.image f = L ×ˢ M := by
  have hsub : S.image f ⊆ L ×ˢ M := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    exact hmap a ha
  apply eq_of_subset_of_card_le hsub
  rw [card_image_of_injOn hinj,card_product,hcard]

/-- Exact crossing carrier. The row index is the actual positive stride.
The four functions name consecutive crossing pairs at the two cuts. -/
structure Geometry where
  S L R Lo Hi : Finset ℤ
  u v w z : ℤ → ℤ
  left : ∀ a ∈ S, u a ∈ L
  right : ∀ a ∈ S, z a ∈ R
  step : ∀ a ∈ S, v a = u a+a ∧ z a = w a+a
  split : ∀ a ∈ S,
    (v a ∈ Lo ∧ w a ∈ Hi ∧ v a ≠ w a) ∨
      (v a = w a ∧ (v a ∈ Lo ∨ w a ∈ Hi))
  disjoint : Disjoint Lo Hi

def lowRows (g : Geometry) : Finset ℤ := g.S.filter (fun a => g.v a ∈ g.Lo)
def highRows (g : Geometry) : Finset ℤ := g.S.filter (fun a => g.w a ∈ g.Hi)
def singles (g : Geometry) : Finset ℤ := g.S.filter (fun a => g.v a = g.w a)
def multi (g : Geometry) : Finset ℤ := g.S \ singles g

theorem actual_partition (g : Geometry) :
    lowRows g ∪ highRows g = g.S ∧ lowRows g ∩ highRows g = multi g := by
  classical
  constructor
  · ext a
    simp only [lowRows,highRows,mem_union,mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro ha
      rcases g.split a ha with h|h
      · exact Or.inl ⟨ha,h.1⟩
      · exact h.2.elim (fun hv => Or.inl ⟨ha,hv⟩) (fun hw => Or.inr ⟨ha,hw⟩)
  · ext a
    simp only [lowRows,highRows,multi,singles,mem_inter,mem_sdiff,mem_filter]
    constructor
    · rintro ⟨⟨ha,hv⟩,⟨_,hw⟩⟩
      refine ⟨ha,?_⟩
      rintro ⟨_,he⟩
      exact (Finset.disjoint_left.mp g.disjoint) hv (he.symm ▸ hw)
    · rintro ⟨ha,hn⟩
      rcases g.split a ha with h|h
      · exact ⟨⟨ha,h.1⟩,⟨ha,h.2.1⟩⟩
      · exact False.elim (hn ⟨ha,h.1⟩)

/-- The original rows themselves supply both complete crossing maps. -/
theorem full_crossings (g : Geometry)
    (hs : g.S.card = 13) (hc : (singles g).card = 10)
    (hl : g.L.card = 4) (hr : g.R.card = 4)
    (hlo : g.Lo.card = 2) (hhi : g.Hi.card = 2) :
    (lowRows g).image (fun a => (g.u a,g.v a)) = g.L ×ˢ g.Lo ∧
    (highRows g).image (fun a => (g.w a,g.z a)) = g.Hi ×ˢ g.R := by
  classical
  have lp : ∀ a ∈ lowRows g, (g.u a,g.v a) ∈ g.L ×ˢ g.Lo := by
    intro a ha
    obtain ⟨hs',hv⟩ := mem_filter.mp ha
    exact mem_product.mpr ⟨g.left a hs',hv⟩
  have rp : ∀ a ∈ highRows g, (g.w a,g.z a) ∈ g.Hi ×ˢ g.R := by
    intro a ha
    obtain ⟨hs',hw⟩ := mem_filter.mp ha
    exact mem_product.mpr ⟨hw,g.right a hs'⟩
  have li : Set.InjOn (fun a => (g.u a,g.v a)) (lowRows g : Set ℤ) := by
    intro a ha b hb he
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    have h1 := (g.step a (mem_filter.mp ha).1).1
    have h2 := (g.step b (mem_filter.mp hb).1).1
    dsimp at e1 e2
    omega
  have ri : Set.InjOn (fun a => (g.w a,g.z a)) (highRows g : Set ℤ) := by
    intro a ha b hb he
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    have h1 := (g.step a (mem_filter.mp ha).1).2
    have h2 := (g.step b (mem_filter.mp hb).1).2
    dsimp at e1 e2
    omega
  have hpl := card_le_card_of_injOn _ lp li
  have hpr := card_le_card_of_injOn _ rp ri
  rw [card_product,hl,hlo] at hpl
  rw [card_product,hhi,hr] at hpr
  have hpart := actual_partition g
  have hcount := saturated_counts g.S (lowRows g) (highRows g) (singles g)
    hs hc (filter_subset _ _) hpart.1 hpart.2 (by omega) (by omega)
  exact ⟨rectangle_full _ _ _ _ lp li (by rw [hl,hlo]; exact hcount.1),
    rectangle_full _ _ _ _ rp ri (by rw [hhi,hr]; exact hcount.2)⟩

/-- Extract actual crossing witnesses without inventing new strides. -/
theorem low_witness (g : Geometry)
    (h : (lowRows g).image (fun a => (g.u a,g.v a)) = g.L ×ˢ g.Lo)
    {x b : ℤ} (hx : x ∈ g.L) (hb : b ∈ g.Lo) :
    ∃ a ∈ g.S, g.u a=x ∧ g.v a=b := by
  have hm : (x,b) ∈ (lowRows g).image (fun a => (g.u a,g.v a)) := by
    rw [h]
    exact mem_product.mpr ⟨hx,hb⟩
  obtain ⟨a,ha,he⟩ := mem_image.mp hm
  exact ⟨a,(mem_filter.mp ha).1,congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem high_witness (g : Geometry)
    (h : (highRows g).image (fun a => (g.w a,g.z a)) = g.Hi ×ˢ g.R)
    {b y : ℤ} (hb : b ∈ g.Hi) (hy : y ∈ g.R) :
    ∃ a ∈ g.S, g.w a=b ∧ g.z a=y := by
  have hm : (b,y) ∈ (highRows g).image (fun a => (g.w a,g.z a)) := by
    rw [h]
    exact mem_product.mpr ⟨hb,hy⟩
  obtain ⟨a,ha,he⟩ := mem_image.mp hm
  exact ⟨a,(mem_filter.mp ha).1,congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem forbidden_left (g : Geometry)
    (h : (lowRows g).image (fun a => (g.u a,g.v a)) = g.L ×ˢ g.Lo)
    {v0 v1 : ℤ} (hv0 : v0 ∈ g.Lo) (hv1 : v1 ∈ g.Lo) (hne : v0 ≠ v1) :
    AvoidsGap (fun x => x ∈ g.L) (v1-v0) := by
  intro x y hx hy he
  obtain ⟨a,ha,hu,hv⟩ := low_witness g h hx hv0
  obtain ⟨b,hb,hu',hv'⟩ := low_witness g h hy hv1
  have h1 := (g.step a ha).1
  have h2 := (g.step b hb).1
  have hab : a=b := by omega
  subst b
  omega

theorem forbidden_right (g : Geometry)
    (h : (highRows g).image (fun a => (g.w a,g.z a)) = g.Hi ×ˢ g.R)
    {w0 w1 : ℤ} (hw0 : w0 ∈ g.Hi) (hw1 : w1 ∈ g.Hi) (hne : w0 ≠ w1) :
    AvoidsGap (fun x => x ∈ g.R) (w1-w0) := by
  intro x y hx hy he
  obtain ⟨a,ha,hw,hz⟩ := high_witness g h hw0 hx
  obtain ⟨b,hb,hw',hz'⟩ := high_witness g h hw1 hy
  have h1 := (g.step a ha).2
  have h2 := (g.step b hb).2
  have hab : a=b := by omega
  subst b
  omega

/-- Three distinct actual multiple-hit rows exhaust the multiple inventory. -/
theorem multi_exact (g : Geometry) (hs : g.S.card=13)
    (hc : (singles g).card=10) (a b c : ℤ)
    (ha : a ∈ multi g) (hb : b ∈ multi g) (hd : c ∈ multi g)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) :
    multi g = {a,b,c} := by
  classical
  have hsub : ({a,b,c} : Finset ℤ) ⊆ multi g := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hcard : (multi g).card=3 := by
    unfold multi
    rw [card_sdiff_of_subset (filter_subset _ _),hs,hc]
  symm
  apply eq_of_subset_of_card_le hsub
  rw [hcard]
  simp [hab,hac,hbc]

/-- The remaining bridge: exact 13/10 counts create both full rectangles;
three actual two-hit rows occupying the named corners exhaust all
multiple rows, and actual single rows supply the two reflection completions.
No forbidden-gap or completion premise is passed to this theorem. -/
theorem principal_three_corners (g : Geometry)
    (hs : g.S.card=13) (hc : (singles g).card=10)
    (hl : g.L.card=4) (hr : g.R.card=4)
    (hlo : g.Lo.card=2) (hhi : g.Hi.card=2)
    (v0 v1 w0 w1 a00 a01 a10 : ℤ)
    (hv0 : v0 ∈ g.Lo) (hv1 : v1 ∈ g.Lo)
    (hw0 : w0 ∈ g.Hi) (hw1 : w1 ∈ g.Hi)
    (hv : v0≠v1) (hw : w0≠w1)
    (h00 : a00 ∈ g.S ∧ g.v a00=v0 ∧ g.w a00=w0 ∧ g.w a00=g.v a00+a00)
    (h01 : a01 ∈ g.S ∧ g.v a01=v0 ∧ g.w a01=w1 ∧ g.w a01=g.v a01+a01)
    (h10 : a10 ∈ g.S ∧ g.v a10=v1 ∧ g.w a10=w0 ∧ g.w a10=g.v a10+a10) :
    False := by
  classical
  obtain ⟨lf,rf⟩ := full_crossings g hs hc hl hr hlo hhi
  have hneq (v w : ℤ) (hv' : v ∈ g.Lo) (hw' : w ∈ g.Hi) : v ≠ w := by
    intro e
    exact (Finset.disjoint_left.mp g.disjoint) hv' (e.symm ▸ hw')
  have hm (a : ℤ) (ha : a ∈ g.S) (hne : g.v a ≠ g.w a) : a ∈ multi g := by
    simp [multi,singles,ha,hne]
  have e00 := hm a00 h00.1 (by rw [h00.2.1,h00.2.2.1]; exact hneq _ _ hv0 hw0)
  have e01 := hm a01 h01.1 (by rw [h01.2.1,h01.2.2.1]; exact hneq _ _ hv0 hw1)
  have e10 := hm a10 h10.1 (by rw [h10.2.1,h10.2.2.1]; exact hneq _ _ hv1 hw0)
  have ha01 : a00≠a01 := by
    intro e
    rw [e] at h00
    omega
  have ha10 : a00≠a10 := by
    intro e
    rw [e] at h00
    omega
  have hb10 : a01≠a10 := by
    intro e
    rw [e] at h01
    omega
  have hall := multi_exact g hs hc a00 a01 a10 e00 e01 e10 ha01 ha10 hb10
  have p00 := g.step a00 h00.1
  have p01 := g.step a01 h01.1
  have p10 := g.step a10 h10.1
  have lu0 : 2*v0-w0 ∈ g.L := by
    rw [show 2*v0-w0=g.u a00 by omega]
    exact g.left a00 h00.1
  have lu1 : 2*v0-w1 ∈ g.L := by
    rw [show 2*v0-w1=g.u a01 by omega]
    exact g.left a01 h01.1
  have rz0 : 2*w0-v0 ∈ g.R := by
    rw [show 2*w0-v0=g.z a00 by omega]
    exact g.right a00 h00.1
  have rz1 : 2*w0-v1 ∈ g.R := by
    rw [show 2*w0-v1=g.z a10 by omega]
    exact g.right a10 h10.1
  have complL : ∀ x : ℤ, x ∈ g.L → x=2*v1-w0 ∨ 2*v1-x ∈ g.R := by
    intro x hx
    obtain ⟨a,ha,hu,hva⟩ := low_witness g lf hx hv1
    have hstep := g.step a ha
    by_cases he : g.v a = g.w a
    · right
      rw [show 2*v1-x=g.z a by omega]
      exact g.right a ha
    · left
      have hmem := hm a ha he
      rw [hall] at hmem
      simp only [mem_insert,mem_singleton] at hmem
      rcases hmem with rfl|rfl|rfl <;> omega
  have complR : ∀ y : ℤ, y ∈ g.R → y=2*w1-v0 ∨ 2*w1-y ∈ g.L := by
    intro y hy
    obtain ⟨a,ha,hwa,hz⟩ := high_witness g rf hw1 hy
    have hstep := g.step a ha
    by_cases he : g.v a = g.w a
    · right
      rw [show 2*w1-y=g.u a by omega]
      exact g.left a ha
    · left
      have hmem := hm a ha he
      rw [hall] at hmem
      simp only [mem_insert,mem_singleton] at hmem
      rcases hmem with rfl|rfl|rfl <;> omega
  exact three_corners (fun x => x ∈ g.L) (fun y => y ∈ g.R) v0 v1 w0 w1
    hv hw lu0 lu1 rz0 rz1 (forbidden_left g lf hv0 hv1 hv)
    (forbidden_right g rf hw0 hw1 hw) complL complR


/-- Three occupied cells in a two-by-two product determine the missing
corner. The other three cells can be labeled without any order premise. -/
theorem three_cells (L R : Finset ℤ) (E : Finset (ℤ × ℤ))
    (hl : L.card=2) (hr : R.card=2) (he : E.card=3)
    (hsub : E ⊆ L ×ˢ R) :
    ∃ v0 v1 w0 w1 : ℤ,
      v0 ∈ L ∧ v1 ∈ L ∧ w0 ∈ R ∧ w1 ∈ R ∧ v0≠v1 ∧ w0≠w1 ∧
      (v0,w0) ∈ E ∧ (v0,w1) ∈ E ∧ (v1,w0) ∈ E := by
  classical
  have hh : ((L ×ˢ R) \ E).card = 1 := by
    rw [card_sdiff_of_subset hsub,card_product,hl,hr,he]
  obtain ⟨p,hp⟩ := card_eq_one.mp hh
  have hpm : p ∈ (L ×ˢ R) \ E := by rw [hp]; simp
  obtain ⟨hprod,_⟩ := mem_sdiff.mp hpm
  obtain ⟨hv1,hw1⟩ := mem_product.mp hprod
  have hl' : (L.erase p.1).card=1 := by rw [card_erase_of_mem hv1,hl]
  have hr' : (R.erase p.2).card=1 := by rw [card_erase_of_mem hw1,hr]
  obtain ⟨v0,hv⟩ := card_eq_one.mp hl'
  obtain ⟨w0,hw⟩ := card_eq_one.mp hr'
  have hv' : v0 ∈ L.erase p.1 := by rw [hv]; simp
  have hw' : w0 ∈ R.erase p.2 := by rw [hw]; simp
  obtain ⟨hvn,hv0⟩ := mem_erase.mp hv'
  obtain ⟨hwn,hw0⟩ := mem_erase.mp hw'
  have present (x y : ℤ) (hx : x ∈ L) (hy : y ∈ R)
      (hne : (x,y) ≠ p) : (x,y) ∈ E := by
    by_contra hn
    have hm : (x,y) ∈ (L ×ˢ R) \ E := mem_sdiff.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hn⟩
    rw [hp,mem_singleton] at hm
    exact hne hm
  exact ⟨v0,p.1,w0,p.2,hv0,hv1,hw0,hw1,hvn,hwn,
    present _ _ hv0 hw0 (fun h => hvn (congrArg Prod.fst h)),
    present _ _ hv0 hw1 (fun h => hvn (congrArg Prod.fst h)),
    present _ _ hv1 hw0 (fun h => hwn (congrArg Prod.snd h))⟩

/-- Removes the explicit three-corner witnesses: they are extracted
from the actual multiple rows as soon as every such row has two hits. -/
theorem principal_of_two_hits (g : Geometry)
    (hs : g.S.card=13) (hc : (singles g).card=10)
    (hl : g.L.card=4) (hr : g.R.card=4)
    (hlo : g.Lo.card=2) (hhi : g.Hi.card=2)
    (htwo : ∀ a ∈ g.S, g.v a ≠ g.w a → g.w a = g.v a+a) :
    False := by
  classical
  have hd : (multi g).card=3 := by
    unfold multi
    rw [card_sdiff_of_subset (filter_subset _ _),hs,hc]
  have hrow (a : ℤ) (ha : a ∈ multi g) :
      a ∈ g.S ∧ g.v a ≠ g.w a := by
    obtain ⟨hsa,hn⟩ := mem_sdiff.mp ha
    exact ⟨hsa,fun he => hn (mem_filter.mpr ⟨hsa,he⟩)⟩
  let f (a : ℤ) := (g.v a,g.w a)
  let E := (multi g).image f
  have hi : Set.InjOn f (multi g : Set ℤ) := by
    intro a ha b hb he
    have h1 := hrow a ha
    have h2 := hrow b hb
    have e1 := htwo a h1.1 h1.2
    have e2 := htwo b h2.1 h2.2
    have ev := congrArg Prod.fst he
    have ew := congrArg Prod.snd he
    dsimp [f] at ev ew
    omega
  have he : E.card=3 := by
    change ((multi g).image f).card=3
    rw [card_image_of_injOn hi,hd]
  have hsub : E ⊆ g.Lo ×ˢ g.Hi := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨hsa,hn⟩ := hrow a ha
    rcases g.split a hsa with h|h
    · exact mem_product.mpr ⟨h.1,h.2.1⟩
    · exact False.elim (hn h.1)
  obtain ⟨v0,v1,w0,w1,hv0,hv1,hw0,hw1,hv,hw,h00,h01,h10⟩ :=
    three_cells g.Lo g.Hi E hlo hhi he hsub
  have witness (v w : ℤ) (h : (v,w) ∈ E) :
      ∃ a ∈ g.S, g.v a=v ∧ g.w a=w ∧ g.w a=g.v a+a := by
    obtain ⟨a,ha,eq⟩ := mem_image.mp h
    obtain ⟨hsa,hn⟩ := hrow a ha
    exact ⟨a,hsa,congrArg Prod.fst eq,congrArg Prod.snd eq,htwo a hsa hn⟩
  obtain ⟨a00,ha00⟩ := witness _ _ h00
  obtain ⟨a01,ha01⟩ := witness _ _ h01
  obtain ⟨a10,ha10⟩ := witness _ _ h10
  exact principal_three_corners g hs hc hl hr hlo hhi
    v0 v1 w0 w1 a00 a01 a10 hv0 hv1 hw0 hw1 hv hw ha00 ha01 ha10

/-- Actual interval closure: for a stride with three consecutive
middle multiples, the same divisor forces the extra outer points
needed by the three-middle obstruction. G is exactly the original
divisibility union, represented by its membership iff. -/
theorem actual_three_hit_impossible (g : Geometry) (G : Finset ℤ)
    (k N v0 v1 w0 w1 a : ℤ)
    (hs : g.S.card=13) (hc : (singles g).card=10)
    (hl : g.L.card=4) (hr : g.R.card=4)
    (hlo : g.Lo.card=2) (hhi : g.Hi.card=2)
    (hLo : g.Lo={v0,v1}) (hHi : g.Hi={w0,w1})
    (h01 : v0<v1) (h12 : v1<w0) (h23 : w0<w1)
    (hG : ∀ x : ℤ, x ∈ G ↔ k<x ∧ x<k+3*N ∧ ∃ d ∈ g.S, d ∣ x)
    (hleft : ∀ x ∈ G, x≤k+N → x ∈ g.L)
    (hright : ∀ x ∈ G, k+2*N<x → x ∈ g.R)
    (hmid : ∀ x ∈ G, k+N<x → x≤k+2*N → x ∈ g.Lo ∪ g.Hi)
    (ha : a ∈ g.S) (ha0 : 0<a)
    (hu : g.u a≤k+N) (hv : k+N<g.v a)
    (hm : g.v a+2*a≤k+2*N)
    (hz : k+2*N<g.z a) (hz' : g.z a≤k+2*N+a)
    (hud : a ∣ g.u a) (hzd : a ∣ g.z a) :
    False := by
  classical
  obtain ⟨lf,rf⟩ := full_crossings g hs hc hl hr hlo hhi
  have hst := g.step a ha
  have hb := three_middle_outer_bounds k N a (g.u a) (g.v a) (g.z a)
    hst.1 hv hm hz'
  have put (x : ℤ) (hlo' : k<x) (hhi' : x<k+3*N) (hd : a∣x) : x∈G :=
    (hG x).mpr ⟨hlo',hhi',a,ha,hd⟩
  have hvm : a ∣ g.v a := by rw [hst.1]; exact dvd_add hud (dvd_refl a)
  have hv1m : a ∣ g.v a+a := dvd_add hvm (dvd_refl a)
  have hv2m : a ∣ g.v a+2*a := by
    rw [show g.v a+2*a=g.v a+a+a by omega]
    exact dvd_add hv1m (dvd_refl a)
  have midcase (x : ℤ) (hx : k+N<x) (hy : x≤k+2*N) (hd : a∣x) :
      x=v0 ∨ x=v1 ∨ x=w0 ∨ x=w1 := by
    have hh := hmid x (put x (by omega) (by omega) hd) hx hy
    rw [hLo,hHi] at hh
    simpa only [mem_union,mem_insert,mem_singleton,or_assoc] using hh
  have hup : g.u a-a ∈ g.L :=
    hleft _ (put _ hb.2.1 (by omega) (dvd_sub hud (dvd_refl a))) (by omega)
  have hzp : g.z a+a ∈ g.R :=
    hright _ (put _ (by omega) hb.2.2 (dvd_add hzd (dvd_refl a))) (by omega)
  apply three_middle_impossible (fun x => x ∈ g.L) (fun x => x ∈ g.R)
    v0 v1 w0 w1 (g.v a) a (g.u a) (g.z a) h01 h12 h23 ha0
    (midcase _ hv (by omega) hvm)
    (midcase _ (by omega) (by omega) hv1m)
    (midcase _ (by omega) hm hv2m)
    hup (g.left a ha) (g.right a ha) hzp
  · apply forbidden_left g lf
    · simp [hLo]
    · simp [hLo]
    · omega
  · apply forbidden_right g rf
    · simp [hHi]
    · simp [hHi]
    · omega

#print axioms three_cells
#print axioms principal_of_two_hits
#print axioms actual_three_hit_impossible
#print axioms saturated_counts
#print axioms rectangle_full
#print axioms actual_partition
#print axioms full_crossings
#print axioms low_witness
#print axioms high_witness
#print axioms forbidden_left
#print axioms forbidden_right
#print axioms multi_exact
#print axioms principal_three_corners
end Erdos650SaturationBridge
