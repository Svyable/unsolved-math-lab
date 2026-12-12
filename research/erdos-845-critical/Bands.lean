import Lean

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Critical.Bands

def InBand (c : Nat) (R n : Int) : Prop :=
  (c : Int) - R ≤ 2 * n ∧ 2 * n ≤ (c : Int) + R

/-- Separated doubled-center bands order all their integer points. -/
theorem separated_bands_lt (a b L : Nat) (R x y : Int)
    (hab : a + L ≤ b) (hsep : 2 * R < (L : Int))
    (hx : InBand a R x) (hy : InBand b R y) : x < y := by
  unfold InBand at hx hy
  omega

/-- Within-band injectivity and actual center separation give a duplicate-free union. -/
theorem flatMap_nodup (centers : List Nat) (values : Nat → List Int)
    (L : Nat) (R : Int)
    (hgap : centers.Pairwise (fun a b => a + L ≤ b))
    (hsep : 2 * R < (L : Int))
    (hband : ∀ c ∈ centers, ∀ n ∈ values c, InBand c R n)
    (hnd : ∀ c ∈ centers, (values c).Nodup) :
    (centers.flatMap values).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨hnd, ?_⟩
  apply List.Pairwise.imp_of_mem ?_ hgap
  intro a b ha hb hab x hx y hy
  have hlt := separated_bands_lt a b L R x y hab hsep
    (hband a ha x hx) (hband b hb y hy)
  omega

/-- Exact cardinality assembly; no measure or asymptotic input. -/
theorem flatMap_count (centers : List Nat) (values : Nat → List Int) (M : Nat)
    (hcount : ∀ c ∈ centers, M ≤ 2 * (values c).length) :
    centers.length * M ≤ 2 * (centers.flatMap values).length := by
  induction centers with
  | nil => simp
  | cons c cs ih =>
      have hc := hcount c (by simp)
      have ht := ih (fun a ha => hcount a (by simp [ha]))
      simp only [List.length_cons, List.flatMap_cons, List.length_append,
        Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega

theorem mem_flatMap_iff (centers : List Nat) (values : Nat → List Int) (n : Int) :
    n ∈ centers.flatMap values ↔ ∃ c, c ∈ centers ∧ n ∈ values c :=
  List.mem_flatMap

/-- Every concrete representation or property survives the union unchanged. -/
theorem flatMap_preserves (centers : List Nat) (values : Nat → List Int)
    (P : Int → Prop) (hP : ∀ c ∈ centers, ∀ n ∈ values c, P n) :
    ∀ n ∈ centers.flatMap values, P n := by
  intro n hn
  obtain ⟨c, hc, hcn⟩ := List.mem_flatMap.mp hn
  exact hP c hc n hcn

def fixtureValues (c : Nat) : List Int :=
  if c = 4 then [1, 2, 3] else [5, 6, 7]

theorem positive_fixture :
    ([4, 12].flatMap fixtureValues).Nodup ∧
    ([4, 12] : List Nat).length * 6 = 2 * ([4, 12].flatMap fixtureValues).length := by
  decide

/-- Equality of center separation with twice the radius permits a collision. -/
theorem touching_bands_falsifier :
    InBand 0 2 1 ∧ InBand 4 2 1 ∧
    ¬ (([0, 4] : List Nat).flatMap (fun _ => ([1] : List Int))).Nodup := by
  unfold InBand
  decide

/-- Separating centers alone cannot repair duplicate values inside one band. -/
theorem within_band_falsifier :
    InBand 0 0 0 ∧
    ¬ (([0] : List Nat).flatMap (fun _ => ([0, 0] : List Int))).Nodup := by
  unfold InBand
  decide

#print axioms separated_bands_lt
#print axioms flatMap_nodup
#print axioms flatMap_count
#print axioms mem_flatMap_iff
#print axioms flatMap_preserves
#print axioms positive_fixture
#print axioms touching_bands_falsifier
#print axioms within_band_falsifier

end Erdos845Critical.Bands
