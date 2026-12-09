module

public import Lean

@[expose] public section

/-!
# Supporting algebraic statements for cyclic-cover spectra

Pilot only. These are conditional support lemmas, not the exact-spectrum or
rank-growth theorem. Group operations and their laws are explicit. The
recognition, generation and evaluation hypotheses have not all been instantiated.
The deliberate proof holes are confined to this independent Challenge module.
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

def Word.reindex {J T : Type} (p : J → T) : Word J → Word T
  | .one => .one
  | .letter j => .letter (p j)
  | .mul w z => .mul (w.reindex p) (z.reindex p)
  | .inv w => .inv (w.reindex p)

def Generates {G J : Type} (g : Ops G) (a : J → G) : Prop :=
  ∀ x, ∃ w : Word J, w.eval g a = x

def diff {G : Type} (g : Ops G) (b : Nat → G) (i : Nat) : G :=
  g.mul (b i) (g.inv (b (i+1)))

def MarkerAt {G : Type} (g : Ops G) (b : Nat → G)
    (p R : Nat) (u v : G) : Prop :=
  (∀ j, j < R → b (p+j) = g.e) ∧ b (p+R) = u ∧ b (p+R+1) = v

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
  sorry

theorem marker_orbit_rigid {G : Type} (g : Ops G) (f : Hom g g)
    (b c : Nat → G) (u v : G) (p R k : Nat)
    (positive : 0 < R) (inside : p+R+1 ≤ k)
    (marker : MarkerAt g b p R u v)
    (recognize : ∀ z, z+R+1 ≤ k →
      (∀ j, j < R → c (z+j) = c z) → MarkerAt g c z R u v)
    (gen : Generates g (fun j : Bool => if j then u else v))
    (related : ∀ i, i < k → diff g c i = f.f (diff g b i)) :
    (∀ x, f.f x = x) ∧ ∀ i, i ≤ k → b i = c i := by
  sorry

theorem marker_breaks_short_period {G : Type} (g : Ops G)
    (b : Nat → G) (p R k t : Nat) (u v : G)
    (marker : MarkerAt g b p R u v) (hu : u ≠ g.e)
    (ht : 0 < t) (htR : t < R) (inside : p+R+1 ≤ k) :
    ∃ i j : Nat, i < k ∧ j < k ∧ j = i+t ∧
      diff g b i = g.e ∧ diff g b j ≠ g.e := by
  sorry

theorem reconstructed_relator {G J : Type} (g : Ops G)
    (b : Nat → G) (W : Word J) (offset : J → Nat)
    (i : Nat)
    (here : W.eval g (fun j => diff g b (i + offset j)) = b i)
    (next : W.eval g (fun j => diff g b (i+1 + offset j)) = b (i+1)) :
    g.mul (diff g b i) (W.eval g (fun j => diff g b (i+1 + offset j))) =
      W.eval g (fun j => diff g b (i + offset j)) := by
  sorry

theorem vanishing_reindex_kills_generator {G J T : Type}
    (g : Ops G) (W : Word J) (p : J → T)
    (a b : T → G) (x : G)
    (ha : (W.reindex p).eval g a = g.e)
    (hb : (W.reindex p).eval g b = g.e)
    (rel : g.mul x (W.eval g (fun j => b (p j))) =
      W.eval g (fun j => a (p j))) :
    x = g.e := by
  sorry

theorem constant_window_forbidden {G J : Type} (g : Ops G)
    (W : Word J) (a b : J → G) (x : G)
    (same : ∀ j, a j = b j)
    (rel : g.mul x (W.eval g b) = W.eval g a) :
    x = g.e := by
  sorry

end CyclicSpectrumAlgebra
