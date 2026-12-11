import CollisionLift
import OwnershipPaths

set_option warningAsError true
namespace SidonOwnerBudget

open SidonCollisionLift
abbrev Owner := Int × Int

def span (p : Owner) : Int := p.2 - p.1

def multiplicity (os : List Owner) (d : Int) : Nat :=
  match os with
  | [] => 0
  | p::ps => (if span p = d then 1 else 0) + multiplicity ps d

theorem multiplicity_tail (p : Owner) (os : List Owner) (d : Int) :
    multiplicity os d ≤ multiplicity (p::os) d := by
  change _ ≤ (if span p = d then 1 else 0) + _
  omega

theorem multiplicity_pos {os : List Owner} {p : Owner} {d : Int}
    (hp : p ∈ os) (hd : span p = d) : 1 ≤ multiplicity os d := by
  induction os with
  | nil => simp at hp
  | cons a os ih =>
    rcases List.mem_cons.mp hp with h | h
    · subst p
      simp [multiplicity, hd]
    · exact Nat.le_trans (ih h) (multiplicity_tail a os d)

/-- Two genuinely distinct owners consume at least two occurrences. -/
theorem multiplicity_two {os : List Owner} {p q : Owner} {d : Int}
    (hp : p ∈ os) (hq : q ∈ os) (hn : p ≠ q)
    (hdp : span p = d) (hdq : span q = d) :
    2 ≤ multiplicity os d := by
  induction os with
  | nil => simp at hp
  | cons a os ih =>
    rcases List.mem_cons.mp hp with h | h
    · subst p
      have hqt : q ∈ os := by
        rcases List.mem_cons.mp hq with e | e
        · exact (hn e.symm).elim
        · exact e
      have h1 := multiplicity_pos hqt hdq
      simp only [multiplicity, if_pos hdp]
      omega
    · rcases List.mem_cons.mp hq with e | e
      · subst q
        have h1 := multiplicity_pos h hdp
        simp only [multiplicity, if_pos hdq]
        omega
      · exact Nat.le_trans (ih h e) (multiplicity_tail a os d)

theorem multiplicity_zero {os : List Owner} {d : Int}
    (h : ∀ p ∈ os, span p ≠ d) : multiplicity os d = 0 := by
  induction os with
  | nil => rfl
  | cons p os ih =>
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp [multiplicity, hp, ht]

theorem multiplicity_le_one {os : List Owner} {d : Int}
    (nd : os.Nodup)
    (h : ∀ p ∈ os, ∀ q ∈ os, span p = d → span q = d → p = q) :
    multiplicity os d ≤ 1 := by
  induction os with
  | nil => simp [multiplicity]
  | cons p os ih =>
    have hnd := List.nodup_cons.mp nd
    by_cases hp : span p = d
    · have hz : multiplicity os d = 0 := by
        apply multiplicity_zero
        intro q hq he
        have eq := h p (by simp) q (List.mem_cons_of_mem _ hq) hp he
        apply hnd.1
        rw [eq]
        exact hq
      simp [multiplicity, hp, hz]
    · have ht := ih hnd.2 (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      simpa [multiplicity, hp] using ht

def bins (os : List Owner) (ds : List Int) (w : Int → Nat) : List (Nat × Nat) :=
  ds.map fun d => (w d, multiplicity os d)

def budget (os : List Owner) (ds : List Int) (w : Int → Nat) : Nat :=
  weightedExcess (bins os ds w)

theorem bin_cost (os : List Owner) (ds : List Int) (w : Int → Nat)
    {d : Int} (hd : d ∈ ds) :
    w d * excess (multiplicity os d) ≤ budget os ds w := by
  induction ds with
  | nil => simp at hd
  | cons a ds ih =>
    change _ ≤ w a * excess (multiplicity os a) + budget os ds w
    rcases List.mem_cons.mp hd with h | h
    · subst d
      omega
    · have ht := ih h
      omega

theorem conflict_cost {os : List Owner} {ds : List Int} {w : Int → Nat}
    {p q : Owner} {d : Int} (hp : p ∈ os) (hq : q ∈ os)
    (hn : p ≠ q) (hpd : span p = d) (hqd : span q = d) (hd : d ∈ ds) :
    w d ≤ budget os ds w := by
  have hm := multiplicity_two hp hq hn hpd hqd
  have he : 1 ≤ excess (multiplicity os d) := by unfold excess; omega
  have h := Nat.mul_le_mul_left (w d) he
  rw [Nat.mul_one] at h
  exact Nat.le_trans h (bin_cost os ds w hd)

/-- Complete physical owner table: no positive pair of marks can be hidden. -/
def Complete (A : Int → Prop) (os : List Owner) : Prop :=
  ∀ x y, A x → A y → x < y → (x,y) ∈ os

def Sound (A : Int → Prop) (os : List Owner) : Prop :=
  ∀ p ∈ os, A p.1 ∧ A p.2 ∧ p.1 < p.2

def Covers (A : Int → Prop) (ds : List Int) : Prop :=
  ∀ x y, A x → A y → x < y → y-x ∈ ds

def CollisionAt (A : Int → Prop) (d : Int) : Prop :=
  ∃ x y u v, A x ∧ A y ∧ A u ∧ A v ∧
    x < y ∧ u < v ∧ y-x = d ∧ v-u = d ∧ ((x,y) : Owner) ≠ (u,v)

theorem physical_collision_cost {A : Int → Prop} {os : List Owner}
    {ds : List Int} {w : Int → Nat} {d : Int}
    (hc : Complete A os) (hd : d ∈ ds) (h : CollisionAt A d) :
    w d ≤ budget os ds w := by
  obtain ⟨x,y,u,v,hx,hy,hu,hv,hxy,huv,h1,h2,hn⟩ := h
  exact conflict_cost (hc x y hx hy hxy) (hc u v hu hv huv) hn
    (by simpa [span] using h1) (by simpa [span] using h2) hd

/-- Zero weighted collision budget on a complete, positively weighted
distance support forces actual Sidon uniqueness. -/
theorem sidon_of_zero {A : Int → Prop} {os : List Owner}
    {ds : List Int} {w : Int → Nat}
    (hc : Complete A os) (cover : Covers A ds)
    (positive : ∀ d ∈ ds, 0 < w d) (zero : budget os ds w = 0) :
    SidonOwnerPaths.Sidon A := by
  intro x y u v hx hy hu hv hxy huv he
  by_cases h : ((x,y) : Owner) = (u,v)
  · exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · have hd := cover x y hx hy hxy
    have hp := positive (y-x) hd
    have hcost := physical_collision_cost (w := w) hc hd
      ⟨x,y,u,v,hx,hy,hu,hv,hxy,huv,rfl,he.symm,h⟩
    omega

theorem zero_of_sidon {A : Int → Prop} {os : List Owner}
    {ds : List Int} {w : Int → Nat}
    (hs : SidonOwnerPaths.Sidon A) (sound : Sound A os) (nd : os.Nodup) :
    budget os ds w = 0 := by
  apply (weighted_zero_excess_iff (bins os ds w)).mpr
  intro p hp _
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hp
  change multiplicity os d ≤ 1
  apply multiplicity_le_one nd
  intro a ha b hb h1 h2
  obtain ⟨hax,hay,hal⟩ := sound a ha
  obtain ⟨hbx,hby,hbl⟩ := sound b hb
  have he : a.2-a.1 = b.2-b.1 := by
    change span a = span b
    exact h1.trans h2.symm
  obtain ⟨e1,e2⟩ := hs a.1 a.2 b.1 b.2 hax hay hbx hby hal hbl he
  exact Prod.ext e1 e2

theorem zero_budget_iff_sidon {A : Int → Prop} {os : List Owner}
    {ds : List Int} {w : Int → Nat}
    (complete : Complete A os) (sound : Sound A os) (nd : os.Nodup)
    (cover : Covers A ds) (positive : ∀ d ∈ ds, 0 < w d) :
    budget os ds w = 0 ↔ SidonOwnerPaths.Sidon A :=
  ⟨sidon_of_zero complete cover positive, fun hs => zero_of_sidon hs sound nd⟩

/-- The two diagonal paths of a nondegenerate endpoint-label rectangle
force a real arithmetic collision even without assuming Sidon. The
collision is in the common total span or the right-label difference. -/
theorem rectangle_collision (A : Int → Prop) (N a b c d x y z u v t : Int)
    (hx : A x) (hy : A y) (hz : A z) (hu : A u) (hv : A v) (ht : A t)
    (hb : A b) (hd : A d)
    (hxy : x < y) (hyz : y < z) (_huv : u < v) (_hvt : v < t)
    (hvb : v < b) (_hyd : y < d)
    (ne : b ≠ d)
    (e1 : y-x = N+a-b) (e2 : z-y = N+c-d)
    (e3 : v-u = N+a-d) (e4 : t-v = N+c-b) :
    CollisionAt A (z-x) ∨ CollisionAt A (d-b) ∨ CollisionAt A (b-d) := by
  by_cases same : ((x,z) : Owner) = (u,t)
  · have hxu := congrArg Prod.fst same
    change x = u at hxu
    by_cases lt : b < d
    · right; left
      have hvy : v < y := by omega
      refine ⟨b,d,v,y,hb,hd,hv,hy,lt,hvy,rfl,by omega,?_⟩
      intro eq
      have he := congrArg Prod.fst eq
      change b = v at he
      omega
    · right; right
      have hdb : d < b := by omega
      have hyv : y < v := by omega
      refine ⟨d,b,y,v,hd,hb,hy,hv,hdb,hyv,rfl,by omega,?_⟩
      intro eq
      have he := congrArg Prod.fst eq
      change d = y at he
      omega
  · left
    exact ⟨x,z,u,t,hx,hz,hu,ht,by omega,by omega,rfl,by omega,same⟩

/-- A rectangle certificate charges a positive minimum weight if all
positive differences are covered. Unlike the old forbidden-rectangle
theorem, this conclusion does not assume a Sidon set. -/
theorem collision_floor {A : Int → Prop} {os : List Owner}
    {ds : List Int} {w : Int → Nat} (m : Nat)
    (complete : Complete A os) (cover : Covers A ds)
    (floor : ∀ d ∈ ds, m ≤ w d) {d : Int} (h : CollisionAt A d) :
    m ≤ budget os ds w := by
  have hm : d ∈ ds := by
    obtain ⟨x,y,_,_,hx,hy,_,_,hlt,_,he,_,_⟩ := h
    rw [← he]
    exact cover x y hx hy hlt
  exact Nat.le_trans (floor d hm) (physical_collision_cost complete hm h)

#print axioms multiplicity_tail
#print axioms multiplicity_pos
#print axioms multiplicity_two
#print axioms multiplicity_zero
#print axioms multiplicity_le_one
#print axioms bin_cost
#print axioms conflict_cost
#print axioms physical_collision_cost
#print axioms sidon_of_zero
#print axioms zero_of_sidon
#print axioms zero_budget_iff_sidon
#print axioms rectangle_collision
#print axioms collision_floor

/-- Charge a set of certified conflicting distance bins, not the number of
possibly overlapping witness configurations. With nodup distance support,
each distinct selected bin is charged exactly once. -/
def selectedWeight (ds : List Int) (w : Int → Nat) (test : Int → Bool) : Nat :=
  match ds with
  | [] => 0
  | d::rest => (if test d then w d else 0) + selectedWeight rest w test

theorem selected_conflict_budget {A : Int → Prop} {os : List Owner}
    (ds : List Int) (w : Int → Nat) (test : Int → Bool)
    (complete : Complete A os)
    (valid : ∀ d ∈ ds, test d = true → CollisionAt A d) :
    selectedWeight ds w test ≤ budget os ds w := by
  induction ds with
  | nil => simp [selectedWeight, budget, bins, weightedExcess]
  | cons d ds ih =>
    have ht := ih (fun a ha => valid a (List.mem_cons_of_mem _ ha))
    change (if test d then w d else 0) + selectedWeight ds w test ≤
      w d * excess (multiplicity os d) + budget os ds w
    cases htest : test d with
    | false =>
      simp only [htest, Bool.false_eq_true, if_false, Nat.zero_add]
      omega
    | true =>
      obtain ⟨x,y,u,v,hx,hy,hu,hv,hxy,huv,h1,h2,hn⟩ :=
        valid d (by simp) htest
      have hm := multiplicity_two (complete x y hx hy hxy)
        (complete u v hu hv huv) hn (by simpa [span] using h1)
        (by simpa [span] using h2)
      have he : 1 ≤ excess (multiplicity os d) := by unfold excess; omega
      have hw := Nat.mul_le_mul_left (w d) he
      rw [Nat.mul_one] at hw
      simp only [htest, if_true]
      exact Nat.add_le_add hw ht

#print axioms selected_conflict_budget
end SidonOwnerBudget
