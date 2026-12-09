import Lean

/-!
# Normal intersection and finite interpolation
An elementary abstract group proof, using explicit group operations and laws.
No custom axioms are declared. Simplicity and noncommutativity are hypotheses,
not proofs about a particular alternating group. This isolates the algebraic
mechanism used in the cyclic-spectrum manuscript.
-/

namespace CyclicSpectrumAlgebra

structure Ops (G : Type) where
  e : G
  mul : G → G → G
  inv : G → G
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul e a = a
  mul_one : ∀ a, mul a e = a
  inv_mul : ∀ a, mul (inv a) a = e
  mul_inv : ∀ a, mul a (inv a) = e

def conj {G : Type} (g : Ops G) (a b : G) : G :=
  g.mul (g.mul a b) (g.inv a)

def comm {G : Type} (g : Ops G) (a b : G) : G :=
  g.mul (conj g a b) (g.inv b)

structure Normal {G : Type} (g : Ops G) (P : G → Prop) : Prop where
  one_mem : P g.e
  mul_mem : ∀ a b, P a → P b → P (g.mul a b)
  inv_mem : ∀ a, P a → P (g.inv a)
  conj_mem : ∀ a b, P b → P (conj g a b)

structure Hom {G Q : Type} (g : Ops G) (q : Ops Q) where
  f : G → Q
  map_one : f g.e = q.e
  map_mul : ∀ a b, f (g.mul a b) = q.mul (f a) (f b)
  map_inv : ∀ a, f (g.inv a) = q.inv (f a)

def Simple {Q : Type} (q : Ops Q) : Prop :=
  ∀ P : Q → Prop, Normal q P → (∃ a, P a ∧ a ≠ q.e) → ∀ a, P a

def SurjOn {G Q : Type} {g : Ops G} {q : Ops Q}
    (f : Hom g q) (P : G → Prop) : Prop :=
  ∀ y, ∃ x, P x ∧ f.f x = y

theorem inv_one {G : Type} (g : Ops G) : g.inv g.e = g.e := by
  calc
    g.inv g.e = g.mul g.e (g.inv g.e) := (g.one_mul _).symm
    _ = g.e := g.mul_inv _

theorem map_conj {G Q : Type} {g : Ops G} {q : Ops Q}
    (f : Hom g q) (a b : G) :
    f.f (conj g a b) = conj q (f.f a) (f.f b) := by
  simp only [conj, f.map_mul, f.map_inv]

theorem map_comm {G Q : Type} {g : Ops G} {q : Ops Q}
    (f : Hom g q) (a b : G) :
    f.f (comm g a b) = comm q (f.f a) (f.f b) := by
  simp only [comm, f.map_mul, map_conj, f.map_inv]

theorem inter_normal {G : Type} {g : Ops G} {P R : G → Prop}
    (hp : Normal g P) (hr : Normal g R) :
    Normal g (fun a => P a ∧ R a) := by
  constructor
  · exact ⟨hp.one_mem, hr.one_mem⟩
  · intro a b ha hb
    exact ⟨hp.mul_mem a b ha.1 hb.1, hr.mul_mem a b ha.2 hb.2⟩
  · intro a ha
    exact ⟨hp.inv_mem a ha.1, hr.inv_mem a ha.2⟩
  · intro a b hb
    exact ⟨hp.conj_mem a b hb.1, hr.conj_mem a b hb.2⟩

theorem kernel_normal {G Q : Type} {g : Ops G} {q : Ops Q}
    (f : Hom g q) : Normal g (fun a => f.f a = q.e) := by
  constructor
  · exact f.map_one
  · intro a b ha hb
    change f.f (g.mul a b) = q.e
    rw [f.map_mul, ha, hb, q.mul_one]
  · intro a ha
    change f.f (g.inv a) = q.e
    rw [f.map_inv, ha, inv_one]
  · intro a b hb
    change f.f (conj g a b) = q.e
    rw [map_conj, hb]
    unfold conj
    rw [q.mul_one, q.mul_inv]

theorem image_normal {G Q : Type} {g : Ops G} {q : Ops Q}
    (f : Hom g q) (hs : ∀ y, ∃ x, f.f x = y)
    {P : G → Prop} (hp : Normal g P) :
    Normal q (fun y => ∃ x, P x ∧ f.f x = y) := by
  constructor
  · exact ⟨g.e, hp.one_mem, f.map_one⟩
  · intro a b ha hb
    obtain ⟨x, hx, ex⟩ := ha
    obtain ⟨y, hy, ey⟩ := hb
    exact ⟨g.mul x y, hp.mul_mem x y hx hy, by rw [f.map_mul, ex, ey]⟩
  · intro a ha
    obtain ⟨x, hx, ex⟩ := ha
    exact ⟨g.inv x, hp.inv_mem x hx, by rw [f.map_inv, ex]⟩
  · intro a b hb
    obtain ⟨x, ex⟩ := hs a
    obtain ⟨y, hy, ey⟩ := hb
    exact ⟨conj g x y, hp.conj_mem x y hy, by rw [map_conj, ex, ey]⟩

theorem comm_mem_inter {G : Type} {g : Ops G} {P R : G → Prop}
    (hp : Normal g P) (hr : Normal g R) (a b : G)
    (ha : P a) (hb : R b) : P (comm g a b) ∧ R (comm g a b) := by
  constructor
  · have h := hp.mul_mem a (conj g b (g.inv a)) ha
        (hp.conj_mem b (g.inv a) (hp.inv_mem a ha))
    unfold comm conj at *
    rw [g.assoc a b (g.inv a), g.assoc a (g.mul b (g.inv a)) (g.inv b)]
    exact h
  · exact hr.mul_mem (conj g a b) (g.inv b) (hr.conj_mem a b hb) (hr.inv_mem b hb)

theorem comm_ne_one {G : Type} (g : Ops G) (a b : G)
    (h : g.mul a b ≠ g.mul b a) : comm g a b ≠ g.e := by
  intro he
  have h1 : g.mul (comm g a b) b = g.mul (g.mul a b) (g.inv a) := by
    unfold comm conj
    rw [g.assoc (g.mul (g.mul a b) (g.inv a)) (g.inv b) b, g.inv_mul, g.mul_one]
  have h2 : g.mul (g.mul (comm g a b) b) a = g.mul a b := by
    rw [h1, g.assoc (g.mul a b) (g.inv a) a, g.inv_mul, g.mul_one]
  rw [he, g.one_mul] at h2
  exact h h2.symm

/-- A nontrivial normal image in a simple target is the entire target. -/
theorem normal_surj {G Q : Type} {g : Ops G} {q : Ops Q}
    (f : Hom g q) (hs : ∀ y, ∃ x, f.f x = y) (simple : Simple q)
    {P : G → Prop} (hp : Normal g P)
    (hne : ∃ x, P x ∧ f.f x ≠ q.e) : SurjOn f P := by
  obtain ⟨x, hx, hfx⟩ := hne
  exact simple _ (image_normal f hs hp) ⟨f.f x, ⟨x, hx, rfl⟩, hfx⟩

/-- The intersection of two normal subgroups surjecting onto a nonabelian
simple group still surjects onto it. No finiteness assumption is needed. -/
theorem inter_surj {G Q : Type} {g : Ops G} {q : Ops Q}
    (f : Hom g q) (simple : Simple q)
    (nonab : ∃ a b, q.mul a b ≠ q.mul b a)
    {P R : G → Prop} (hp : Normal g P) (hr : Normal g R)
    (sp : SurjOn f P) (sr : SurjOn f R) :
    SurjOn f (fun a => P a ∧ R a) := by
  obtain ⟨u, v, huv⟩ := nonab
  obtain ⟨a, ha, ea⟩ := sp u
  obtain ⟨b, hb, eb⟩ := sr v
  apply normal_surj f (fun y => by obtain ⟨z, _, hz⟩ := sp y; exact ⟨z, hz⟩)
      simple (inter_normal hp hr)
  refine ⟨comm g a b, comm_mem_inter hp hr a b ha hb, ?_⟩
  rw [map_comm, ea, eb]
  exact comm_ne_one q u v huv

/-- Any normal subgroup containing the commutators surjects onto a
nonabelian simple quotient. This handles the derived subgroup constraint. -/
theorem commutators_surj {G Q : Type} {g : Ops G} {q : Ops Q}
    (f : Hom g q) (hs : ∀ y, ∃ x, f.f x = y)
    (simple : Simple q) (nonab : ∃ a b, q.mul a b ≠ q.mul b a)
    {P : G → Prop} (hp : Normal g P) (hc : ∀ a b, P (comm g a b)) :
    SurjOn f P := by
  obtain ⟨u, v, huv⟩ := nonab
  obtain ⟨a, ea⟩ := hs u
  obtain ⟨b, eb⟩ := hs v
  apply normal_surj f hs simple hp
  refine ⟨comm g a b, hc a b, ?_⟩
  rw [map_comm, ea, eb]
  exact comm_ne_one q u v huv

def restricted {G Q I : Type} {g : Ops G} {q : Ops Q}
    (f : I → Hom g q) (P : G → Prop) : List I → G → Prop
  | [], a => P a
  | j :: js, a => (f j).f a = q.e ∧ restricted f P js a

theorem restricted_normal {G Q I : Type} {g : Ops G} {q : Ops Q}
    (f : I → Hom g q) {P : G → Prop} (hp : Normal g P)
    (js : List I) : Normal g (restricted f P js) := by
  induction js with
  | nil => exact hp
  | cons j js ih => exact inter_normal (kernel_normal (f j)) ih

theorem restricted_spec {G Q I : Type} {g : Ops G} {q : Ops Q}
    (f : I → Hom g q) (P : G → Prop) (js : List I) (a : G) :
    restricted f P js a ↔ P a ∧ ∀ j ∈ js, (f j).f a = q.e := by
  induction js with
  | nil => simp [restricted]
  | cons j js ih =>
    simp only [restricted, ih, List.mem_cons]
    constructor
    · intro h
      refine ⟨h.2.1, ?_⟩
      intro i hi
      cases hi with
      | inl he => rw [he]; exact h.1
      | inr hm => exact h.2.2 i hm
    · intro h
      exact ⟨h.2 j (Or.inl rfl), h.1, fun i hi => h.2 i (Or.inr hi)⟩

theorem isolate {G Q I : Type} {g : Ops G} {q : Ops Q}
    (f : I → Hom g q) (simple : Simple q)
    (nonab : ∃ a b, q.mul a b ≠ q.mul b a)
    {P : G → Prop} (hp : Normal g P)
    (sp : ∀ i, SurjOn (f i) P)
    (separate : ∀ i j, i ≠ j → ∃ a, (f j).f a = q.e ∧ (f i).f a ≠ q.e)
    (i : I) (js : List I) (havoid : i ∉ js) :
    SurjOn (f i) (restricted f P js) := by
  induction js with
  | nil => exact sp i
  | cons j js ih =>
    have hij : i ≠ j := fun he => havoid (List.mem_cons.mpr (Or.inl he))
    have hn : i ∉ js := fun hm => havoid (List.mem_cons.mpr (Or.inr hm))
    have sk : SurjOn (f i) (fun a => (f j).f a = q.e) :=
      normal_surj (f i) (fun y => by obtain ⟨z, _, hz⟩ := sp i y; exact ⟨z, hz⟩)
        simple (kernel_normal (f j)) (separate i j hij)
    exact inter_surj (f i) simple nonab (kernel_normal (f j))
      (restricted_normal f hp js) sk (ih hn)

/-- Simultaneous interpolation on an arbitrary finite list of coordinates,
inside any normal subgroup mapping onto every simple target. The separation
hypothesis is a concrete kernel witness for each ordered pair of coordinates. -/
theorem interpolate {G Q I : Type} [DecidableEq I] {g : Ops G} {q : Ops Q}
    (f : I → Hom g q) (simple : Simple q)
    (nonab : ∃ a b, q.mul a b ≠ q.mul b a)
    {P : G → Prop} (hp : Normal g P)
    (sp : ∀ i, SurjOn (f i) P)
    (separate : ∀ i j, i ≠ j → ∃ a, (f j).f a = q.e ∧ (f i).f a ≠ q.e)
    (target : I → Q) (js : List I) :
    ∃ a, P a ∧ ∀ j ∈ js, (f j).f a = target j := by
  induction js with
  | nil => exact ⟨g.e, hp.one_mem, by simp⟩
  | cons i js ih =>
    obtain ⟨a, ha, ea⟩ := ih
    by_cases h : i ∈ js
    · refine ⟨a, ha, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with he | hm
      · rw [he]; exact ea i h
      · exact ea j hm
    · obtain ⟨b, hb, eb⟩ := isolate f simple nonab hp sp separate i js h
        (q.mul (q.inv ((f i).f a)) (target i))
      have spec := (restricted_spec f P js b).mp hb
      refine ⟨g.mul a b, hp.mul_mem a b ha spec.1, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with he | hm
      · subst j
        rw [(f i).map_mul, eb, ← q.assoc, q.mul_inv, q.one_mul]
      · rw [(f j).map_mul, ea j hm, spec.2 j hm, q.mul_one]

/-- The word-interpolation specialization: the normal subgroup can be the
derived subgroup, or any normal subgroup containing all commutators. -/
theorem interpolate_commutators {G Q I : Type} [DecidableEq I]
    {g : Ops G} {q : Ops Q}
    (f : I → Hom g q) (simple : Simple q)
    (nonab : ∃ a b, q.mul a b ≠ q.mul b a)
    {P : G → Prop} (hp : Normal g P) (hc : ∀ a b, P (comm g a b))
    (hs : ∀ i y, ∃ x, (f i).f x = y)
    (separate : ∀ i j, i ≠ j → ∃ a, (f j).f a = q.e ∧ (f i).f a ≠ q.e)
    (target : I → Q) (js : List I) :
    ∃ a, P a ∧ ∀ j ∈ js, (f j).f a = target j :=
  interpolate f simple nonab hp
    (fun i => commutators_surj (f i) (hs i) simple nonab hp hc) separate target js

#print axioms inter_surj
#print axioms commutators_surj
#print axioms isolate
#print axioms interpolate
#print axioms interpolate_commutators


/-! ## Heterogeneous simple targets and arbitrary finite normal constraints -/

theorem mul_inv_eq_one_of_eq {G : Type} (g : Ops G) {a b : G}
    (h : a = b) : g.mul a (g.inv b) = g.e := by
  rw [h, g.mul_inv]

theorem eq_of_mul_inv_eq_one {G : Type} (g : Ops G) {a b : G}
    (h : g.mul a (g.inv b) = g.e) : a = b := by
  calc
    a = g.mul a g.e := (g.mul_one a).symm
    _ = g.mul a (g.mul (g.inv b) b) := by rw [g.inv_mul]
    _ = g.mul (g.mul a (g.inv b)) b := (g.assoc _ _ _).symm
    _ = b := by rw [h, g.one_mul]

/-- Distinct kernels of epimorphisms to simple groups are incomparable.
The targets need not be isomorphic or finite. -/
theorem separator_of_distinct_kernels {G Q R : Type}
    {g : Ops G} {q : Ops Q} {r : Ops R}
    (f : Hom g q) (h : Hom g r)
    (sf : ∀ y, ∃ a, f.f a = y)
    (sh : ∀ y, ∃ a, h.f a = y)
    (simpleR : Simple r)
    (nontrivialQ : ∃ y, y ≠ q.e)
    (different : ¬ ∀ a, f.f a = q.e ↔ h.f a = r.e) :
    ∃ a, h.f a = r.e ∧ f.f a ≠ q.e := by
  classical
  apply Classical.byContradiction
  intro hn
  have included : ∀ a, h.f a = r.e → f.f a = q.e := by
    intro a ha
    apply Classical.byContradiction
    intro hfa
    exact hn ⟨a, ha, hfa⟩
  have witness : ∃ a, f.f a = q.e ∧ h.f a ≠ r.e := by
    apply Classical.byContradiction
    intro hw
    apply different
    intro a
    constructor
    · intro ha
      apply Classical.byContradiction
      intro hha
      exact hw ⟨a, ha, hha⟩
    · exact included a
  have sr : SurjOn h (fun a => f.f a = q.e) :=
    normal_surj h sh simpleR (kernel_normal f) witness
  obtain ⟨y, hy⟩ := nontrivialQ
  obtain ⟨a, ea⟩ := sf y
  obtain ⟨b, fb, hb⟩ := sr (h.f a)
  have hz : h.f (g.mul a (g.inv b)) = r.e := by
    rw [h.map_mul, h.map_inv, hb, r.mul_inv]
  have fz := included (g.mul a (g.inv b)) hz
  rw [f.map_mul, f.map_inv, fb, inv_one, q.mul_one, ea] at fz
  exact hy fz

def heteroRestricted {G I : Type} {Q : I → Type}
    {g : Ops G} {q : (i : I) → Ops (Q i)}
    (f : (i : I) → Hom g (q i)) (P : G → Prop) : List I → G → Prop
  | [], a => P a
  | j :: js, a => (f j).f a = (q j).e ∧ heteroRestricted f P js a

theorem heteroRestricted_normal {G I : Type} {Q : I → Type}
    {g : Ops G} {q : (i : I) → Ops (Q i)}
    (f : (i : I) → Hom g (q i)) {P : G → Prop}
    (hp : Normal g P) (js : List I) :
    Normal g (heteroRestricted f P js) := by
  induction js with
  | nil => exact hp
  | cons j js ih => exact inter_normal (kernel_normal (f j)) ih

theorem heteroRestricted_spec {G I : Type} {Q : I → Type}
    {g : Ops G} {q : (i : I) → Ops (Q i)}
    (f : (i : I) → Hom g (q i)) (P : G → Prop) (js : List I) (a : G) :
    heteroRestricted f P js a ↔ P a ∧ ∀ j ∈ js, (f j).f a = (q j).e := by
  induction js with
  | nil => simp [heteroRestricted]
  | cons j js ih =>
    simp only [heteroRestricted, ih, List.mem_cons]
    constructor
    · intro h
      refine ⟨h.2.1, ?_⟩
      intro i hi
      cases hi with
      | inl he => subst i; exact h.1
      | inr hm => exact h.2.2 i hm
    · intro h
      exact ⟨h.2 j (Or.inl rfl), h.1, fun i hi => h.2 i (Or.inr hi)⟩

theorem hetero_isolate {G I : Type} {Q : I → Type}
    {g : Ops G} {q : (i : I) → Ops (Q i)}
    (f : (i : I) → Hom g (q i))
    (simple : ∀ i, Simple (q i))
    (nonab : ∀ i, ∃ a b, (q i).mul a b ≠ (q i).mul b a)
    {P : G → Prop} (hp : Normal g P)
    (sp : ∀ i, SurjOn (f i) P)
    (separate : ∀ i j, i ≠ j → ∃ a, (f j).f a = (q j).e ∧ (f i).f a ≠ (q i).e)
    (i : I) (js : List I) (havoid : i ∉ js) :
    SurjOn (f i) (heteroRestricted f P js) := by
  induction js with
  | nil => exact sp i
  | cons j js ih =>
    have hij : i ≠ j := fun he => havoid (List.mem_cons.mpr (Or.inl he))
    have hn : i ∉ js := fun hm => havoid (List.mem_cons.mpr (Or.inr hm))
    have sk : SurjOn (f i) (fun a => (f j).f a = (q j).e) :=
      normal_surj (f i) (fun y => by obtain ⟨z, _, hz⟩ := sp i y; exact ⟨z, hz⟩)
        (simple i) (kernel_normal (f j)) (separate i j hij)
    exact inter_surj (f i) (simple i) (nonab i) (kernel_normal (f j))
      (heteroRestricted_normal f hp js) sk (ih hn)

theorem hetero_interpolate {G I : Type} [DecidableEq I] {Q : I → Type}
    {g : Ops G} {q : (i : I) → Ops (Q i)}
    (f : (i : I) → Hom g (q i))
    (simple : ∀ i, Simple (q i))
    (nonab : ∀ i, ∃ a b, (q i).mul a b ≠ (q i).mul b a)
    {P : G → Prop} (hp : Normal g P)
    (sp : ∀ i, SurjOn (f i) P)
    (separate : ∀ i j, i ≠ j → ∃ a, (f j).f a = (q j).e ∧ (f i).f a ≠ (q i).e)
    (target : (i : I) → Q i) (js : List I) :
    ∃ a, P a ∧ ∀ j ∈ js, (f j).f a = target j := by
  induction js with
  | nil => exact ⟨g.e, hp.one_mem, by simp⟩
  | cons i js ih =>
    obtain ⟨a, ha, ea⟩ := ih
    by_cases h : i ∈ js
    · refine ⟨a, ha, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with he | hm
      · subst j; exact ea i h
      · exact ea j hm
    · obtain ⟨b, hb, eb⟩ := hetero_isolate f simple nonab hp sp separate i js h
        ((q i).mul ((q i).inv ((f i).f a)) (target i))
      have spec := (heteroRestricted_spec f P js b).mp hb
      refine ⟨g.mul a b, hp.mul_mem a b ha spec.1, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with he | hm
      · subst j
        rw [(f i).map_mul, eb, ← (q i).assoc, (q i).mul_inv, (q i).one_mul]
      · rw [(f j).map_mul, ea j hm, spec.2 j hm, (q j).mul_one]

/-- A list of normal constraints, not necessarily kernels of simple targets. -/
def constraints {G : Type} (P : G → Prop) : List (G → Prop) → G → Prop
  | [], a => P a
  | R :: rs, a => R a ∧ constraints P rs a

theorem constraints_normal {G : Type} {g : Ops G} {P : G → Prop}
    (hp : Normal g P) (rs : List (G → Prop))
    (hr : ∀ R ∈ rs, Normal g R) : Normal g (constraints P rs) := by
  induction rs with
  | nil => exact hp
  | cons R rs ih =>
    exact inter_normal (hr R (List.mem_cons.mpr (Or.inl rfl)))
      (ih (fun T ht => hr T (List.mem_cons.mpr (Or.inr ht))))

theorem constraints_spec {G : Type} (P : G → Prop)
    (rs : List (G → Prop)) (a : G) :
    constraints P rs a ↔ P a ∧ ∀ R ∈ rs, R a := by
  induction rs with
  | nil => simp [constraints]
  | cons R rs ih =>
    simp only [constraints, ih, List.mem_cons]
    constructor
    · intro h
      refine ⟨h.2.1, ?_⟩
      intro T ht
      rcases ht with he | hm
      · subst T; exact h.1
      · exact h.2.2 T hm
    · intro h
      exact ⟨h.2 R (Or.inl rfl), h.1, fun T ht => h.2 T (Or.inr ht)⟩

theorem constraints_surj {G Q : Type} {g : Ops G} {q : Ops Q}
    (f : Hom g q) (hs : ∀ y, ∃ x, f.f x = y)
    (simple : Simple q) (nonab : ∃ a b, q.mul a b ≠ q.mul b a)
    {P : G → Prop} (hp : Normal g P) (sp : SurjOn f P)
    (rs : List (G → Prop))
    (hr : ∀ R ∈ rs, Normal g R)
    (hne : ∀ R ∈ rs, ∃ a, R a ∧ f.f a ≠ q.e) :
    SurjOn f (constraints P rs) := by
  induction rs with
  | nil => exact sp
  | cons R rs ih =>
    have hR := hr R (List.mem_cons.mpr (Or.inl rfl))
    have htail : ∀ T ∈ rs, Normal g T :=
      fun T ht => hr T (List.mem_cons.mpr (Or.inr ht))
    have sR := normal_surj f hs simple hR (hne R (List.mem_cons.mpr (Or.inl rfl)))
    exact inter_surj f simple nonab hR (constraints_normal hp rs htail)
      sR (ih htail (fun T ht => hne T (List.mem_cons.mpr (Or.inr ht))))

/-- Heterogeneous interpolation in a normal subgroup containing all
commutators, subject to finitely many additional normal constraints.
Distinct kernels and nontrivial constraint images are sufficient. -/
theorem constrained_interpolation {G I : Type} [DecidableEq I] {Q : I → Type}
    {g : Ops G} {q : (i : I) → Ops (Q i)}
    (f : (i : I) → Hom g (q i))
    (simple : ∀ i, Simple (q i))
    (nonab : ∀ i, ∃ a b, (q i).mul a b ≠ (q i).mul b a)
    (nontrivial : ∀ i, ∃ y, y ≠ (q i).e)
    (hs : ∀ i y, ∃ a, (f i).f a = y)
    (different : ∀ i j, i ≠ j →
      ¬ ∀ a, (f i).f a = (q i).e ↔ (f j).f a = (q j).e)
    {P : G → Prop} (hp : Normal g P)
    (hc : ∀ a b, P (comm g a b))
    (rs : List (G → Prop)) (hr : ∀ R ∈ rs, Normal g R)
    (hne : ∀ i R, R ∈ rs → ∃ a, R a ∧ (f i).f a ≠ (q i).e)
    (target : (i : I) → Q i) (js : List I) :
    ∃ a, P a ∧ (∀ R ∈ rs, R a) ∧ ∀ i ∈ js, (f i).f a = target i := by
  have sp : ∀ i, SurjOn (f i) (constraints P rs) := fun i =>
    constraints_surj (f i) (hs i) (simple i) (nonab i) hp
      (commutators_surj (f i) (hs i) (simple i) (nonab i) hp hc)
      rs hr (hne i)
  have sep : ∀ i j, i ≠ j →
      ∃ a, (f j).f a = (q j).e ∧ (f i).f a ≠ (q i).e := fun i j hij =>
    separator_of_distinct_kernels (f i) (f j) (hs i) (hs j)
      (simple j) (nontrivial i) (different i j hij)
  obtain ⟨a, ha, ea⟩ := hetero_interpolate f simple nonab
    (constraints_normal hp rs hr) sp sep target js
  have spec := (constraints_spec P rs a).mp ha
  exact ⟨a, spec.1, spec.2, ea⟩

#print axioms separator_of_distinct_kernels
#print axioms hetero_interpolate
#print axioms constraints_surj
#print axioms constrained_interpolation


/-! ## Equal kernels, isomorphisms and periodic-kernel witnesses

These lemmas connect the hypotheses of constrained_interpolation to
generating-tuple orbit separation and periodic identifications.
-/

theorem fiber_eq_iff_of_equal_kernels {G Q R : Type}
    {g : Ops G} {q : Ops Q} {r : Ops R}
    (f : Hom g q) (h : Hom g r)
    (same : ∀ a, f.f a = q.e ↔ h.f a = r.e)
    (a b : G) : f.f a = f.f b ↔ h.f a = h.f b := by
  constructor
  · intro e
    have he : f.f (g.mul a (g.inv b)) = q.e := by
      rw [f.map_mul, f.map_inv, e, q.mul_inv]
    have hh := (same (g.mul a (g.inv b))).mp he
    rw [h.map_mul, h.map_inv] at hh
    exact eq_of_mul_inv_eq_one r hh
  · intro e
    have he : h.f (g.mul a (g.inv b)) = r.e := by
      rw [h.map_mul, h.map_inv, e, r.mul_inv]
    have hf := (same (g.mul a (g.inv b))).mpr he
    rw [f.map_mul, f.map_inv] at hf
    exact eq_of_mul_inv_eq_one q hf

/-- Equal kernels of surjections induce a bijective homomorphism of targets
which identifies the two evaluation maps. Neither simplicity nor finiteness
is needed. -/
theorem equal_kernels_target_iso {G Q R : Type}
    {g : Ops G} {q : Ops Q} {r : Ops R}
    (f : Hom g q) (h : Hom g r)
    (sf : ∀ y, ∃ a, f.f a = y)
    (sh : ∀ y, ∃ a, h.f a = y)
    (same : ∀ a, f.f a = q.e ↔ h.f a = r.e) :
    ∃ iso : Hom q r,
      (∀ a b, iso.f a = iso.f b → a = b) ∧
      (∀ y, ∃ x, iso.f x = y) ∧
      (∀ a, iso.f (f.f a) = h.f a) := by
  classical
  let lift : Q → G := fun y => Classical.choose (sf y)
  have hl : ∀ y, f.f (lift y) = y :=
    fun y => Classical.choose_spec (sf y)
  let phi : Q → R := fun y => h.f (lift y)
  have factor : ∀ a, phi (f.f a) = h.f a := by
    intro a
    exact (fiber_eq_iff_of_equal_kernels f h same (lift (f.f a)) a).mp (hl (f.f a))
  have one : phi q.e = r.e := by
    calc
      phi q.e = phi (f.f g.e) := by rw [f.map_one]
      _ = h.f g.e := factor g.e
      _ = r.e := h.map_one
  have mul : ∀ a b, phi (q.mul a b) = r.mul (phi a) (phi b) := by
    intro a b
    calc
      phi (q.mul a b) = phi (f.f (g.mul (lift a) (lift b))) := by
        rw [f.map_mul, hl a, hl b]
      _ = h.f (g.mul (lift a) (lift b)) := factor _
      _ = r.mul (phi a) (phi b) := h.map_mul _ _
  have inv : ∀ a, phi (q.inv a) = r.inv (phi a) := by
    intro a
    calc
      phi (q.inv a) = phi (f.f (g.inv (lift a))) := by
        rw [f.map_inv, hl a]
      _ = h.f (g.inv (lift a)) := factor _
      _ = r.inv (phi a) := h.map_inv _
  refine ⟨⟨phi, one, mul, inv⟩, ?_, ?_, factor⟩
  · intro a b e
    change h.f (lift a) = h.f (lift b) at e
    have he := (fiber_eq_iff_of_equal_kernels f h same (lift a) (lift b)).mpr e
    rw [hl a, hl b] at he
    exact he
  · intro y
    obtain ⟨a, ea⟩ := sh y
    exact ⟨f.f a, (factor a).trans ea⟩

/-- The contrapositive needed for tuple evaluations: if no target
isomorphism carries all the indicated entries, the kernels are different.
The generating property is expressed by surjectivity of the maps. -/
theorem distinct_kernels_of_tuple_orbits {G Q R J : Type}
    {g : Ops G} {q : Ops Q} {r : Ops R}
    (f : Hom g q) (h : Hom g r)
    (sf : ∀ y, ∃ a, f.f a = y)
    (sh : ∀ y, ∃ a, h.f a = y)
    (letters : J → G)
    (noIso : ¬ ∃ iso : Hom q r,
      (∀ a b, iso.f a = iso.f b → a = b) ∧
      (∀ y, ∃ x, iso.f x = y) ∧
      (∀ j, iso.f (f.f (letters j)) = h.f (letters j))) :
    ¬ ∀ a, f.f a = q.e ↔ h.f a = r.e := by
  intro same
  obtain ⟨iso, inj, surj, fact⟩ := equal_kernels_target_iso f h sf sh same
  exact noIso ⟨iso, inj, surj, fun j => fact (letters j)⟩

/-- A pair of letters identified by a constraint map but distinguished by
an evaluation map supplies a nonidentity image of the constraint kernel. -/
theorem periodic_kernel_witness {G Q R : Type}
    {g : Ops G} {q : Ops Q} {r : Ops R}
    (f : Hom g q) (p : Hom g r) (a b : G)
    (identified : p.f a = p.f b) (distinguished : f.f a ≠ f.f b) :
    ∃ z, p.f z = r.e ∧ f.f z ≠ q.e := by
  refine ⟨g.mul a (g.inv b), ?_, ?_⟩
  · rw [p.map_mul, p.map_inv, identified, r.mul_inv]
  · intro hz
    rw [f.map_mul, f.map_inv] at hz
    exact distinguished (eq_of_mul_inv_eq_one q hz)

/-- A direct application of the periodic witness to a list of normal
constraints. Here the maps identifying letters may have arbitrary targets. -/
theorem periodic_constraints_interpolate {G I J T : Type} [DecidableEq I]
    {Q : I → Type} {R : T → Type}
    {g : Ops G} {q : (i : I) → Ops (Q i)} {r : (t : T) → Ops (R t)}
    (f : (i : I) → Hom g (q i)) (p : (t : T) → Hom g (r t))
    (letters : J → G)
    (simple : ∀ i, Simple (q i))
    (nonab : ∀ i, ∃ a b, (q i).mul a b ≠ (q i).mul b a)
    (nontrivial : ∀ i, ∃ y, y ≠ (q i).e)
    (hs : ∀ i y, ∃ a, (f i).f a = y)
    (noIso : ∀ i j, i ≠ j → ¬ ∃ iso : Hom (q i) (q j),
      (∀ a b, iso.f a = iso.f b → a = b) ∧
      (∀ y, ∃ x, iso.f x = y) ∧
      (∀ l, iso.f ((f i).f (letters l)) = (f j).f (letters l)))
    {P : G → Prop} (hp : Normal g P)
    (hc : ∀ a b, P (comm g a b))
    (ts : List T)
    (collision : ∀ i t, t ∈ ts → ∃ a b : J,
      (p t).f (letters a) = (p t).f (letters b) ∧
      (f i).f (letters a) ≠ (f i).f (letters b))
    (target : (i : I) → Q i) (js : List I) :
    ∃ a, P a ∧ (∀ t ∈ ts, (p t).f a = (r t).e) ∧
      ∀ i ∈ js, (f i).f a = target i := by
  let rs := ts.map (fun t => fun a => (p t).f a = (r t).e)
  have normal : ∀ N ∈ rs, Normal g N := by
    intro N hn
    obtain ⟨t, _, eq⟩ := List.mem_map.mp hn
    rw [← eq]
    exact kernel_normal (p t)
  have nonzero : ∀ i N, N ∈ rs → ∃ a, N a ∧ (f i).f a ≠ (q i).e := by
    intro i N hn
    obtain ⟨t, ht, eq⟩ := List.mem_map.mp hn
    rw [← eq]
    obtain ⟨a, b, ea, eb⟩ := collision i t ht
    exact periodic_kernel_witness (f i) (p t) (letters a) (letters b) ea eb
  have different : ∀ i j, i ≠ j →
      ¬ ∀ a, (f i).f a = (q i).e ↔ (f j).f a = (q j).e :=
    fun i j hij => distinct_kernels_of_tuple_orbits
      (f i) (f j) (hs i) (hs j) letters (noIso i j hij)
  obtain ⟨a, ha, hrs, htarget⟩ := constrained_interpolation
    f simple nonab nontrivial hs different hp hc rs normal nonzero target js
  refine ⟨a, ha, ?_, htarget⟩
  intro t ht
  exact hrs _ (List.mem_map.mpr ⟨t, ht, rfl⟩)

#print axioms equal_kernels_target_iso
#print axioms distinct_kernels_of_tuple_orbits
#print axioms periodic_kernel_witness
#print axioms periodic_constraints_interpolate


/-! ## Word evaluation and the finite-window coding bridge

Words here are syntax trees, not a quotient construction of the free group.
The lifting theorem explicitly assumes the source group is generated by the
specified letters. It does not claim a free group has already been constructed.
-/

inductive Word (J : Type) where
  | one : Word J
  | letter : J → Word J
  | mul : Word J → Word J → Word J
  | inv : Word J → Word J

def Word.eval {J G : Type} (g : Ops G) (a : J → G) : Word J → G
  | .one => g.e
  | .letter j => a j
  | .mul w z => g.mul (w.eval g a) (z.eval g a)
  | .inv w => g.inv (w.eval g a)

theorem word_eval_natural {G Q J : Type} {g : Ops G} {q : Ops Q}
    (f : Hom g q) (letters : J → G) (w : Word J) :
    f.f (w.eval g letters) = w.eval q (fun j => f.f (letters j)) := by
  induction w with
  | one => exact f.map_one
  | letter j => rfl
  | mul w z hw hz =>
    change f.f (g.mul (w.eval g letters) (z.eval g letters)) =
      q.mul (w.eval q _) (z.eval q _)
    rw [f.map_mul, hw, hz]
  | inv w hw =>
    change f.f (g.inv (w.eval g letters)) = q.inv (w.eval q _)
    rw [f.map_inv, hw]

theorem word_eval_congr {G J : Type} (g : Ops G) (a b : J → G)
    (same : ∀ j, a j = b j) (w : Word J) :
    w.eval g a = w.eval g b := by
  induction w with
  | one => rfl
  | letter j => exact same j
  | mul w z hw hz =>
    change g.mul (w.eval g a) (z.eval g a) =
      g.mul (w.eval g b) (z.eval g b)
    rw [hw, hz]
  | inv w hw =>
    change g.inv (w.eval g a) = g.inv (w.eval g b)
    rw [hw]

def Word.reindex {J T : Type} (p : J → T) : Word J → Word T
  | .one => .one
  | .letter j => .letter (p j)
  | .mul w z => .mul (w.reindex p) (z.reindex p)
  | .inv w => .inv (w.reindex p)

theorem word_eval_reindex {G J T : Type} (g : Ops G)
    (p : J → T) (a : T → G) (w : Word J) :
    (w.reindex p).eval g a = w.eval g (fun j => a (p j)) := by
  induction w with
  | one => rfl
  | letter j => rfl
  | mul w z hw hz =>
    change g.mul ((w.reindex p).eval g a) ((z.reindex p).eval g a) =
      g.mul (w.eval g _) (z.eval g _)
    rw [hw, hz]
  | inv w hw =>
    change g.inv ((w.reindex p).eval g a) = g.inv (w.eval g _)
    rw [hw]

def Generates {G J : Type} (g : Ops G) (a : J → G) : Prop :=
  ∀ x, ∃ w : Word J, w.eval g a = x

theorem hom_agree_on_generators {G Q J : Type} {g : Ops G} {q : Ops Q}
    (letters : J → G) (gen : Generates g letters) (f h : Hom g q)
    (same : ∀ j, f.f (letters j) = h.f (letters j)) :
    ∀ x, f.f x = h.f x := by
  intro x
  obtain ⟨w, hw⟩ := gen x
  rw [← hw, word_eval_natural, word_eval_natural]
  exact word_eval_congr q _ _ same w

/-- A word representative of the abstract constrained interpolant.
This uses the generation hypothesis explicitly; no free-group construction
or claim of freeness is hidden in the statement. -/
theorem periodic_word_interpolate {G I J T : Type} [DecidableEq I]
    {Q : I → Type} {R : T → Type}
    {g : Ops G} {q : (i : I) → Ops (Q i)} {r : (t : T) → Ops (R t)}
    (f : (i : I) → Hom g (q i)) (p : (t : T) → Hom g (r t))
    (letters : J → G) (gen : Generates g letters)
    (simple : ∀ i, Simple (q i))
    (nonab : ∀ i, ∃ a b, (q i).mul a b ≠ (q i).mul b a)
    (nontrivial : ∀ i, ∃ y, y ≠ (q i).e)
    (hs : ∀ i y, ∃ a, (f i).f a = y)
    (noIso : ∀ i j, i ≠ j → ¬ ∃ iso : Hom (q i) (q j),
      (∀ a b, iso.f a = iso.f b → a = b) ∧
      (∀ y, ∃ x, iso.f x = y) ∧
      (∀ l, iso.f ((f i).f (letters l)) = (f j).f (letters l)))
    {P : G → Prop} (hp : Normal g P)
    (hc : ∀ a b, P (comm g a b))
    (ts : List T)
    (collision : ∀ i t, t ∈ ts → ∃ a b : J,
      (p t).f (letters a) = (p t).f (letters b) ∧
      (f i).f (letters a) ≠ (f i).f (letters b))
    (target : (i : I) → Q i) (js : List I) :
    ∃ w : Word J, P (w.eval g letters) ∧
      (∀ t ∈ ts, w.eval (r t) (fun l => (p t).f (letters l)) = (r t).e) ∧
      ∀ i ∈ js, w.eval (q i) (fun l => (f i).f (letters l)) = target i := by
  obtain ⟨a, ha, hts, hjs⟩ := periodic_constraints_interpolate
    f p letters simple nonab nontrivial hs noIso hp hc ts collision target js
  obtain ⟨w, hw⟩ := gen a
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [hw]; exact ha
  · intro t ht
    rw [← word_eval_natural (p t), hw]
    exact hts t ht
  · intro i hi
    rw [← word_eval_natural (f i), hw]
    exact hjs i hi

/-! ## Difference sequences and marker rigidity -/

def diff {G : Type} (g : Ops G) (b : Nat → G) (i : Nat) : G :=
  g.mul (b i) (g.inv (b (i+1)))

theorem diff_mul_next {G : Type} (g : Ops G) (b : Nat → G) (i : Nat) :
    g.mul (diff g b i) (b (i+1)) = b i := by
  unfold diff
  rw [g.assoc, g.inv_mul, g.mul_one]

theorem left_cancel {G : Type} (g : Ops G) (a b c : G)
    (h : g.mul a b = g.mul a c) : b = c := by
  have e := congrArg (g.mul (g.inv a)) h
  rw [← g.assoc, g.inv_mul, g.one_mul, ← g.assoc, g.inv_mul, g.one_mul] at e
  exact e

theorem diff_eq_one_iff {G : Type} (g : Ops G) (b : Nat → G) (i : Nat) :
    diff g b i = g.e ↔ b i = b (i+1) := by
  exact ⟨eq_of_mul_inv_eq_one g, mul_inv_eq_one_of_eq g⟩

/-- Equal based difference lists determine the underlying window.
The stronger affine relation allows an arbitrary homomorphism and right
multiplier, so it is applicable to automorphism-orbit comparisons. -/
theorem difference_affine {G Q : Type} {g : Ops G} {q : Ops Q}
    (f : Hom g q) (b : Nat → G) (c : Nat → Q) (h : Q) (k : Nat)
    (start : c 0 = q.mul (f.f (b 0)) h)
    (related : ∀ i, i < k → diff q c i = f.f (diff g b i)) :
    ∀ i, i ≤ k → c i = q.mul (f.f (b i)) h := by
  intro i
  induction i with
  | zero => intro _; exact start
  | succ i ih =>
    intro hi
    have hlt : i < k := by omega
    have prev := ih (by omega)
    apply left_cancel q (diff q c i)
    calc
      q.mul (diff q c i) (c (i+1)) = c i := diff_mul_next q c i
      _ = q.mul (f.f (b i)) h := prev
      _ = q.mul (f.f (g.mul (diff g b i) (b (i+1)))) h := by
        rw [diff_mul_next]
      _ = q.mul (diff q c i) (q.mul (f.f (b (i+1))) h) := by
        rw [f.map_mul, ← related i hlt, q.assoc]

theorem difference_based_injective {G : Type} (g : Ops G)
    (b c : Nat → G) (k : Nat) (start : b 0 = c 0)
    (same : ∀ i, i < k → diff g b i = diff g c i) :
    ∀ i, i ≤ k → b i = c i := by
  intro i
  induction i with
  | zero => intro _; exact start
  | succ i ih =>
    intro hi
    apply left_cancel g (diff g b i)
    calc
      g.mul (diff g b i) (b (i+1)) = b i := diff_mul_next g b i
      _ = c i := ih (by omega)
      _ = g.mul (diff g c i) (c (i+1)) := (diff_mul_next g c i).symm
      _ = g.mul (diff g b i) (c (i+1)) := by rw [same i (by omega)]

def MarkerAt {G : Type} (g : Ops G) (b : Nat → G)
    (p R : Nat) (u v : G) : Prop :=
  (∀ j, j < R → b (p+j) = g.e) ∧ b (p+R) = u ∧ b (p+R+1) = v

/-- The recognition hypothesis is exactly the combinatorial property of the
long-marker code: any complete constant run of length R is a marker.
This theorem proves the algebraic rigidity, not that concrete coding property. -/
theorem marker_orbit_rigid {G : Type} (g : Ops G) (f : Hom g g)
    (b c : Nat → G) (u v : G) (p R k : Nat)
    (positive : 0 < R) (inside : p+R+1 ≤ k)
    (marker : MarkerAt g b p R u v)
    (recognize : ∀ z, z+R+1 ≤ k →
      (∀ j, j < R → c (z+j) = c z) → MarkerAt g c z R u v)
    (gen : Generates g (fun j : Bool => if j then u else v))
    (related : ∀ i, i < k → diff g c i = f.f (diff g b i)) :
    (∀ x, f.f x = x) ∧ ∀ i, i ≤ k → b i = c i := by
  let h := g.mul (g.inv (f.f (b 0))) (c 0)
  have start : c 0 = g.mul (f.f (b 0)) h := by
    dsimp [h]
    rw [← g.assoc, g.mul_inv, g.one_mul]
  have affine := difference_affine f b c h k start related
  have bzero : b p = g.e := by
    simpa using marker.1 0 positive
  have cp : MarkerAt g c p R u v := by
    apply recognize p inside
    intro j hj
    rw [affine (p+j) (by omega), affine p (by omega), marker.1 j hj, bzero]
  have czero : c p = g.e := by
    simpa using cp.1 0 positive
  have he : h = g.e := by
    have e := affine p (by omega)
    rw [czero, bzero, f.map_one, g.one_mul] at e
    exact e.symm
  have fu : f.f u = u := by
    have e := affine (p+R) (by omega)
    rw [cp.2.1, marker.2.1, he, g.mul_one] at e
    exact e.symm
  have fv : f.f v = v := by
    have e := affine (p+R+1) inside
    rw [cp.2.2, marker.2.2, he, g.mul_one] at e
    exact e.symm
  let idh : Hom g g := ⟨fun x => x, rfl, fun _ _ => rfl, fun _ => rfl⟩
  have fixed : ∀ x, f.f x = x := by
    apply hom_agree_on_generators (fun j : Bool => if j then u else v) gen f idh
    intro j
    cases j
    · exact fv
    · exact fu
  refine ⟨fixed, ?_⟩
  intro i hi
  rw [affine i hi, fixed, he, g.mul_one]

/-! ## Local relation witnesses and the forbidden-block obstruction -/

/-- Evaluation of a local word on differences. If it reconstructs the
auxiliary symbols, the corresponding cyclic relation holds. -/
theorem reconstructed_relator {G J : Type} (g : Ops G)
    (b : Nat → G) (W : Word J) (offset : J → Nat)
    (i : Nat)
    (here : W.eval g (fun j => diff g b (i + offset j)) = b i)
    (next : W.eval g (fun j => diff g b (i+1 + offset j)) = b (i+1)) :
    g.mul (diff g b i) (W.eval g (fun j => diff g b (i+1 + offset j))) =
      W.eval g (fun j => diff g b (i + offset j)) := by
  rw [here, next, diff_mul_next]

theorem right_cancel {G : Type} (g : Ops G) (a b c : G)
    (h : g.mul a c = g.mul b c) : a = b := by
  calc
    a = g.mul a g.e := (g.mul_one a).symm
    _ = g.mul a (g.mul c (g.inv c)) := by rw [g.mul_inv]
    _ = g.mul (g.mul a c) (g.inv c) := (g.assoc _ _ _).symm
    _ = g.mul (g.mul b c) (g.inv c) := by rw [h]
    _ = g.mul b (g.mul c (g.inv c)) := g.assoc _ _ _
    _ = b := by rw [g.mul_inv, g.mul_one]

/-- Any constant nonidentity window violating the local relation is
excluded, independent of the actual word. This is the algebraic input
to the finite-representation entropy upper bound. -/
theorem constant_window_forbidden {G J : Type} (g : Ops G)
    (W : Word J) (a b : J → G) (x : G)
    (same : ∀ j, a j = b j)
    (rel : g.mul x (W.eval g b) = W.eval g a) :
    x = g.e := by
  have he := word_eval_congr g a b same W
  apply right_cancel g x g.e (W.eval g b)
  calc
    g.mul x (W.eval g b) = W.eval g a := rel
    _ = W.eval g b := he
    _ = g.mul g.e (W.eval g b) := (g.one_mul _).symm

#print axioms word_eval_natural
#print axioms word_eval_reindex
#print axioms hom_agree_on_generators
#print axioms periodic_word_interpolate
#print axioms difference_affine
#print axioms difference_based_injective
#print axioms marker_orbit_rigid
#print axioms reconstructed_relator
#print axioms constant_window_forbidden


/-! ## Direct marker collisions and trivial-window relations -/

/-- The last identity-to-u difference of a marker differs from the
difference t positions earlier, for every 0 < t < R. These are exactly the
short-period collisions needed for the periodic-kernel witness theorem. -/
theorem marker_breaks_short_period {G : Type} (g : Ops G)
    (b : Nat → G) (p R k t : Nat) (u v : G)
    (marker : MarkerAt g b p R u v) (hu : u ≠ g.e)
    (ht : 0 < t) (htR : t < R) (inside : p+R+1 ≤ k) :
    ∃ i j : Nat, i < k ∧ j < k ∧ j = i+t ∧
      diff g b i = g.e ∧ diff g b j ≠ g.e := by
  let j := p+R-1
  let i := p+R-1-t
  have hij : j = i+t := by dsimp [i,j]; omega
  have hil : i < k := by dsimp [i]; omega
  have hjl : j < k := by dsimp [j]; omega
  have i0 : b i = g.e := by
    have h1 : i = p+(R-1-t) := by dsimp [i]; omega
    rw [h1]
    exact marker.1 _ (by omega)
  have i1 : b (i+1) = g.e := by
    have h1 : i+1 = p+(R-t) := by dsimp [i]; omega
    rw [h1]
    exact marker.1 _ (by omega)
  have j0 : b j = g.e := by
    have h1 : j = p+(R-1) := by dsimp [j]; omega
    rw [h1]
    exact marker.1 _ (by omega)
  have j1 : b (j+1) = u := by
    have h1 : j+1 = p+R := by dsimp [j]; omega
    rw [h1]
    exact marker.2.1
  refine ⟨i,j,hil,hjl,hij,?_,?_⟩
  · apply (diff_eq_one_iff g b i).mpr
    rw [i0,i1]
  · intro h
    have he := (diff_eq_one_iff g b j).mp h
    rw [j0,j1] at he
    exact hu he.symm

/-- If a word evaluates to the identity on the two adjacent windows,
a local cyclic relation forces its generator value to be the identity. -/
theorem trivial_windows_kill_generator {G J : Type} (g : Ops G)
    (W : Word J) (a b : J → G) (x : G)
    (ha : W.eval g a = g.e) (hb : W.eval g b = g.e)
    (rel : g.mul x (W.eval g b) = W.eval g a) :
    x = g.e := by
  rw [ha,hb,g.mul_one] at rel
  exact rel

/-- A periodic word that vanishes under residue identification kills every
generator assignment satisfying the local relations. Here the periodic
specialization is expressed by the same letter map for each of the two
windows; there is no implicit assumption about a free-group presentation. -/
theorem vanishing_reindex_kills_generator {G J T : Type}
    (g : Ops G) (W : Word J) (p : J → T)
    (a b : T → G) (x : G)
    (ha : (W.reindex p).eval g a = g.e)
    (hb : (W.reindex p).eval g b = g.e)
    (rel : g.mul x (W.eval g (fun j => b (p j))) =
      W.eval g (fun j => a (p j))) :
    x = g.e := by
  apply trivial_windows_kill_generator g W _ _ x
  · rw [word_eval_reindex] at ha
    exact ha
  · rw [word_eval_reindex] at hb
    exact hb
  · exact rel

#print axioms marker_breaks_short_period
#print axioms trivial_windows_kill_generator
#print axioms vanishing_reindex_kills_generator


/-! ## Global telescoping and determination by the first n-1 entries -/

def prefixProduct {G : Type} (g : Ops G) (a : Nat → G) : Nat → G
  | 0 => g.e
  | n+1 => g.mul (prefixProduct g a n) (a n)

/-- No commutativity is used: the ordered product telescopes. -/
theorem prefix_mul_endpoint {G : Type} (g : Ops G)
    (a b : Nat → G) (n : Nat)
    (rel : ∀ i, i < n → g.mul (a i) (b (i+1)) = b i) :
    g.mul (prefixProduct g a n) (b n) = b 0 := by
  induction n with
  | zero => exact g.one_mul _
  | succ n ih =>
    have hrel : ∀ i, i < n → g.mul (a i) (b (i+1)) = b i :=
      fun i hi => rel i (by omega)
    change g.mul (g.mul (prefixProduct g a n) (a n)) (b (n+1)) = b 0
    rw [g.assoc, rel n (by omega)]
    exact ih hrel

theorem cyclic_product_one {G : Type} (g : Ops G) (a b : Nat → G)
    (n : Nat) (closed : b n = b 0)
    (rel : ∀ i, i < n → g.mul (a i) (b (i+1)) = b i) :
    prefixProduct g a n = g.e := by
  apply right_cancel g _ _ (b n)
  rw [prefix_mul_endpoint g a b n rel, closed, g.one_mul]

theorem prefixProduct_congr {G : Type} (g : Ops G) (a c : Nat → G)
    (n : Nat) (same : ∀ i, i < n → a i = c i) :
    prefixProduct g a n = prefixProduct g c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change g.mul (prefixProduct g a n) (a n) =
      g.mul (prefixProduct g c n) (c n)
    rw [ih (fun i hi => same i (by omega)), same n (by omega)]

/-- Two closed assignments agreeing on their first n entries agree on
the remaining entry at index n. The closing relation supplies the
missing generator, even in a nonabelian group. -/
theorem closed_assignment_last_unique {G : Type} (g : Ops G)
    (a c b d : Nat → G) (n : Nat)
    (bclosed : b (n+1) = b 0) (dclosed : d (n+1) = d 0)
    (arel : ∀ i, i < n+1 → g.mul (a i) (b (i+1)) = b i)
    (crel : ∀ i, i < n+1 → g.mul (c i) (d (i+1)) = d i)
    (same : ∀ i, i < n → a i = c i) :
    a n = c n := by
  have ap := cyclic_product_one g a b (n+1) bclosed arel
  have cp := cyclic_product_one g c d (n+1) dclosed crel
  have hp := prefixProduct_congr g a c n same
  change g.mul (prefixProduct g a n) (a n) = g.e at ap
  change g.mul (prefixProduct g c n) (c n) = g.e at cp
  apply left_cancel g (prefixProduct g a n)
  rw [ap, hp, cp]

#print axioms prefix_mul_endpoint
#print axioms cyclic_product_one
#print axioms prefixProduct_congr
#print axioms closed_assignment_last_unique

end CyclicSpectrumAlgebra
