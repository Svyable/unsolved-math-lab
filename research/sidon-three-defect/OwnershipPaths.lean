import Lean
set_option warningAsError true

namespace SidonOwnerPaths

/-- The positive-difference form of a linear Sidon set. -/
def Sidon (A : Int → Prop) : Prop :=
  ∀ a b c d : Int, A a → A b → A c → A d →
    a < b → c < d → b - a = d - c → a = c ∧ b = d

/-- Disjoint endpoint and bulk predicates allow a typed owner graph. -/
structure Frame where
  marks : Int → Prop
  left : Int → Prop
  right : Int → Prop
  bulk : Int → Prop
  sidon : Sidon marks
  left_mark : ∀ x, left x → marks x
  right_mark : ∀ x, right x → marks x
  bulk_mark : ∀ x, bulk x → marks x
  left_before : ∀ x y, left x → bulk y → x < y
  right_after : ∀ x y, bulk x → right y → x < y

/-- An edge of the short-owner graph, with physical endpoint labels.
The span is the complement of the long endpoint distance. -/
structure Edge (F : Frame) (N : Int) where
  a : Int
  b : Int
  x : Int
  y : Int
  ha : F.left a
  hb : F.right b
  hx : F.bulk x
  hy : F.bulk y
  rise : x < y
  seam : y - x = N + a - b

theorem equal_span_endpoints {F : Frame} {N : Int}
    (e f : Edge F N) (h : e.y - e.x = f.y - f.x) :
    e.x = f.x ∧ e.y = f.y :=
  F.sidon e.x e.y f.x f.y (F.bulk_mark _ e.hx)
    (F.bulk_mark _ e.hy) (F.bulk_mark _ f.hx) (F.bulk_mark _ f.hy)
    e.rise f.rise h

/-- A shared left label at the same source forces the same right label.
A different right label would duplicate a positive difference. -/
theorem source_left_rigid {F : Frame} {N : Int} (e f : Edge F N)
    (hx : e.x = f.x) (ha : e.a = f.a) : e.b = f.b := by
  have he := e.seam
  have hf := f.seam
  rcases Int.lt_trichotomy e.b f.b with h | h | h
  · have hy : f.y < e.y := by omega
    have hd : f.b - e.b = e.y - f.y := by omega
    have hbad := F.sidon e.b f.b f.y e.y
      (F.right_mark _ e.hb) (F.right_mark _ f.hb)
      (F.bulk_mark _ f.hy) (F.bulk_mark _ e.hy) h hy hd
    have hsep := F.right_after f.y e.b f.hy e.hb
    omega
  · exact h
  · have hy : e.y < f.y := by omega
    have hd : e.b - f.b = f.y - e.y := by omega
    have hbad := F.sidon f.b e.b e.y f.y
      (F.right_mark _ f.hb) (F.right_mark _ e.hb)
      (F.bulk_mark _ e.hy) (F.bulk_mark _ f.hy) h hy hd
    have hsep := F.right_after e.y f.b e.hy f.hb
    omega

theorem source_right_rigid {F : Frame} {N : Int} (e f : Edge F N)
    (hx : e.x = f.x) (hb : e.b = f.b) : e.a = f.a := by
  have he := e.seam
  have hf := f.seam
  rcases Int.lt_trichotomy e.a f.a with h | h | h
  · have hy : e.y < f.y := by omega
    have hd : f.a - e.a = f.y - e.y := by omega
    have hbad := F.sidon e.a f.a e.y f.y
      (F.left_mark _ e.ha) (F.left_mark _ f.ha)
      (F.bulk_mark _ e.hy) (F.bulk_mark _ f.hy) h hy hd
    have hsep := F.left_before e.a e.y e.ha e.hy
    omega
  · exact h
  · have hy : f.y < e.y := by omega
    have hd : e.a - f.a = e.y - f.y := by omega
    have hbad := F.sidon f.a e.a f.y e.y
      (F.left_mark _ f.ha) (F.left_mark _ e.ha)
      (F.bulk_mark _ f.hy) (F.bulk_mark _ e.hy) h hy hd
    have hsep := F.left_before f.a f.y f.ha f.hy
    omega

/-- Two composable two-edge paths with equal total endpoint labels have
the same start and finish, even if initially in unrelated bulk windows. -/
theorem two_path_rigid {F : Frame} {N : Int} (e f g h : Edge F N)
    (hef : e.y = f.x) (hgh : g.y = h.x)
    (hl : e.a + f.a = g.a + h.a)
    (hr : e.b + f.b = g.b + h.b) :
    e.x = g.x ∧ f.y = h.y := by
  have he := e.seam
  have hf := f.seam
  have hg := g.seam
  have hh := h.seam
  have epos : e.x < f.y := by have h1 := e.rise; have h2 := f.rise; omega
  have gpos : g.x < h.y := by have h1 := g.rise; have h2 := h.rise; omega
  have span : f.y - e.x = h.y - g.x := by omega
  exact F.sidon e.x f.y g.x h.y
    (F.bulk_mark _ e.hx) (F.bulk_mark _ f.hy)
    (F.bulk_mark _ g.hx) (F.bulk_mark _ h.hy) epos gpos span

/-- A full rectangle of endpoint labels cannot support both diagonal
two-edge paths. This is not a bound on isolated rectangle edges. -/
theorem rectangle_paths_forbidden {F : Frame} {N : Int}
    (e f g h : Edge F N)
    (hef : e.y = f.x) (hgh : g.y = h.x)
    (ha : e.a = g.a) (hc : f.a = h.a)
    (hb : e.b = h.b) (hd : f.b = g.b)
    (distinct : e.b ≠ f.b) : False := by
  have p := two_path_rigid e f g h hef hgh (by omega) (by omega)
  have eq := source_left_rigid e g p.1 ha
  omega

/-- The other ordering of the second diagonal is forbidden as well. -/
theorem rectangle_paths_swapped_forbidden {F : Frame} {N : Int}
    (e f g h : Edge F N)
    (hef : e.y = f.x) (hgh : g.y = h.x)
    (ha : e.a = h.a) (hc : f.a = g.a)
    (hb : e.b = g.b) (hd : f.b = h.b)
    (distinct : e.a ≠ f.a) : False := by
  have p := two_path_rigid e f g h hef hgh (by omega) (by omega)
  have eq := source_right_rigid e g p.1 hb
  omega

#print axioms equal_span_endpoints
#print axioms source_left_rigid
#print axioms source_right_rigid
#print axioms two_path_rigid
#print axioms rectangle_paths_forbidden
#print axioms rectangle_paths_swapped_forbidden
end SidonOwnerPaths

namespace SidonOwnerPaths

/-- Nonempty directed path. Its type records the two carrier endpoints. -/
inductive Path (F : Frame) (N : Int) : Int → Int → Type where
  | single (e : Edge F N) : Path F N e.x e.y
  | cons (e : Edge F N) {z : Int} (p : Path F N e.y z) : Path F N e.x z

/-- The additive voltage of a path: sum of its seam lengths. -/
def Path.voltage {F : Frame} {N x y : Int} : Path F N x y → Int
  | .single e => N + e.a - e.b
  | .cons e p => N + e.a - e.b + p.voltage

theorem Path.span {F : Frame} {N x y : Int} (p : Path F N x y) :
    p.voltage = y - x := by
  induction p with
  | single e => exact e.seam.symm
  | cons e p ih =>
    change N + e.a - e.b + p.voltage = _
    rw [ih, ← e.seam]
    omega

theorem Path.positive {F : Frame} {N x y : Int} (p : Path F N x y) : x < y := by
  induction p with
  | single e => exact e.rise
  | cons e p ih => have he := e.rise; omega

theorem Path.endpoints_bulk {F : Frame} {N x y : Int} (p : Path F N x y) :
    F.bulk x ∧ F.bulk y := by
  induction p with
  | single e => exact ⟨e.hx, e.hy⟩
  | cons e p ih => exact ⟨e.hx, ih.2⟩

/-- Equal positive voltage forces equal carrier endpoints, for paths of
arbitrary and possibly unequal numbers of edges. -/
theorem path_voltage_rigid {F : Frame} {N x y u v : Int}
    (p : Path F N x y) (q : Path F N u v) (h : p.voltage = q.voltage) :
    x = u ∧ y = v := by
  rw [p.span, q.span] at h
  exact F.sidon x y u v (F.bulk_mark _ p.endpoints_bulk.1)
    (F.bulk_mark _ p.endpoints_bulk.2) (F.bulk_mark _ q.endpoints_bulk.1)
    (F.bulk_mark _ q.endpoints_bulk.2) p.positive q.positive h

#print axioms Path.span
#print axioms Path.positive
#print axioms Path.endpoints_bulk
#print axioms path_voltage_rigid
end SidonOwnerPaths
