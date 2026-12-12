import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option warningAsError true
set_option maxHeartbeats 1600000

open Finset
open scoped Pointwise

namespace Erdos1143.FiberProjection

/-- A difference-injective partial grid with at least m retained cells in
every column forces quadratic growth of the third projection of the full grid.
This is a finite, unconditional corollary of the Plünnecke--Petridis inequality. -/
theorem fiber_projection_bound (X Y : Finset ℤ) (S : Finset (ℤ × ℤ)) (m : ℕ)
    (hXY : S ⊆ X ×ˢ Y)
    (hinj : Set.InjOn (fun p : ℤ × ℤ => p.2 - p.1) (S : Set (ℤ × ℤ)))
    (hfiber : ∀ y ∈ Y, m ≤ (S.filter (fun p => p.2 = y)).card) :
    m * Y.card ^ 2 ≤ ((Y.image (fun y => 2*y)) + (-X)).card ^ 2 := by
  classical
  obtain rfl | hY := Y.eq_empty_or_nonempty
  · simp
  let C := Y.image (fun y => 2*y)
  let D := -X
  have hinj2 : Function.Injective (fun y : ℤ => 2*y) := by
    intro a b h
    omega
  have hCcard : C.card = Y.card := Finset.card_image_iff.mpr hinj2.injOn
  have hC : C.Nonempty := hY.image _
  have hCmem : C ∈ C.powerset.erase ∅ :=
    mem_erase_of_ne_of_mem hC.ne_empty (mem_powerset_self _)
  obtain ⟨U, hU, hmin⟩ :=
    exists_min_image (C.powerset.erase ∅)
      (fun U : Finset ℤ => ((U+D).card : ℚ) / U.card) ⟨C,hCmem⟩
  have hUne : U.Nonempty := by
    exact nonempty_iff_ne_empty.mpr (mem_erase.mp hU).1
  have hUsub : U ⊆ C := mem_powerset.mp (mem_erase.mp hU).2
  have hUq : (0 : ℚ) < U.card := by exact_mod_cast hUne.card_pos
  have hmincross : ∀ U' ⊆ U, (U+D).card * U'.card ≤ (U'+D).card * U.card := by
    intro U' hsub
    obtain rfl | hU' := U'.eq_empty_or_nonempty
    · simp
    have hU'q : (0 : ℚ) < U'.card := by exact_mod_cast hU'.card_pos
    have hr := hmin U' (mem_erase_of_ne_of_mem hU'.ne_empty
      (mem_powerset.mpr (hsub.trans hUsub)))
    exact_mod_cast (div_le_div_iff₀ hUq hU'q).mp hr
  have hratio : (U+D).card * C.card ≤ (C+D).card * U.card := by
    have hCq : (0 : ℚ) < C.card := by exact_mod_cast hC.card_pos
    exact_mod_cast (div_le_div_iff₀ hUq hCq).mp (hmin C hCmem)
  let V := Y.filter (fun y => 2*y ∈ U)
  have hVimage : V.image (fun y => 2*y) = U := by
    ext z
    constructor
    · rintro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp hy).2
    · intro hz
      obtain ⟨y,hy,he⟩ := mem_image.mp (hUsub hz)
      refine mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,?_⟩,he⟩
      simpa [he] using hz
  have hVcard : V.card = U.card := by
    rw [← hVimage, card_image_iff.mpr hinj2.injOn]
  let T := S.filter (fun p => 2*p.2 ∈ U)
  have hTsub : T ⊆ S := filter_subset _ _
  have hmaps : ∀ p ∈ T, p.2 ∈ V := by
    intro p hp
    obtain ⟨hs,hpU⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp (hXY hs)).2,hpU⟩
  have hTfiber (y : ℤ) (hy : y ∈ V) :
      T.filter (fun p => p.2 = y) = S.filter (fun p => p.2 = y) := by
    have hyU := (mem_filter.mp hy).2
    ext p
    simp only [T, mem_filter]
    constructor
    · rintro ⟨⟨hs,_⟩,he⟩
      exact ⟨hs,he⟩
    · rintro ⟨hs,he⟩
      exact ⟨⟨hs,by simpa [he] using hyU⟩,he⟩
  have hTlow : m*U.card ≤ T.card := by
    rw [← hVcard, card_eq_sum_card_fiberwise hmaps]
    calc
      m*V.card = ∑ y ∈ V, m := by simp [Nat.mul_comm]
      _ ≤ ∑ y ∈ V, (T.filter (fun p => p.2 = y)).card := by
        apply sum_le_sum
        intro y hy
        rw [hTfiber y hy]
        exact hfiber y (mem_filter.mp hy).1
  have hTupper : T.card ≤ (U+D+D).card := by
    refine card_le_card_of_injOn (fun p : ℤ × ℤ => 2*(p.2-p.1)) ?_ ?_
    · intro p hp
      have hs := hTsub hp
      have hpX := (mem_product.mp (hXY hs)).1
      have hpU := (mem_filter.mp hp).2
      have hpD : -p.1 ∈ D := by simpa [D] using hpX
      refine mem_add.mpr ⟨2*p.2-p.1,?_, -p.1,hpD,?_⟩
      · exact mem_add.mpr ⟨2*p.2,hpU,-p.1,hpD,by ring⟩
      · ring
    · intro p hp q hq he
      exact hinj (hTsub hp) (hTsub hq) (by omega)
  have hpetridis : (U+D+D).card * U.card ≤ (U+D).card ^ 2 := by
    simpa [add_comm D U, pow_two] using
      (Finset.pluennecke_petridis_inequality_add D hmincross)
  have hgrowth : m * U.card ^ 2 ≤ (U+D).card ^ 2 := by
    calc
      m*U.card^2 = (m*U.card)*U.card := by ring
      _ ≤ (U+D+D).card*U.card := Nat.mul_le_mul_right _ (hTlow.trans hTupper)
      _ ≤ (U+D).card^2 := hpetridis
  have hsquare : ((U+D).card * C.card)^2 ≤ ((C+D).card * U.card)^2 :=
    pow_le_pow_left' hratio 2
  have hfinal : (m * C.card^2) * U.card^2 ≤ (C+D).card^2 * U.card^2 := by
    calc
      (m*C.card^2)*U.card^2 = (m*U.card^2)*C.card^2 := by ring
      _ ≤ (U+D).card^2*C.card^2 := Nat.mul_le_mul_right _ hgrowth
      _ = ((U+D).card*C.card)^2 := by ring
      _ ≤ ((C+D).card*U.card)^2 := hsquare
      _ = (C+D).card^2*U.card^2 := by ring
  have hcancel : m*C.card^2 ≤ (C+D).card^2 :=
    le_of_mul_le_mul_right hfinal (pow_pos hUne.card_pos 2)
  simpa only [hCcard] using hcancel

/-- Deleting h cells removes at most h distinct third-projection values. -/
theorem projection_deletion_bound (X Y : Finset ℤ) (S : Finset (ℤ × ℤ))
    (hXY : S ⊆ X ×ˢ Y) :
    ((Y.image (fun y => 2*y)) + (-X)).card ≤
      (S.image (fun p => 2*p.2-p.1)).card + (X.card*Y.card-S.card) := by
  classical
  let f : ℤ × ℤ → ℤ := fun p => 2*p.2-p.1
  let R := X ×ˢ Y
  have hfull : ((Y.image (fun y => 2*y)) + (-X)) = R.image f := by
    ext z
    constructor
    · intro hz
      obtain ⟨y',hy',x',hx',he⟩ := mem_add.mp hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hy'
      have hx : -x' ∈ X := by simpa using hx'
      refine mem_image.mpr ⟨(-x',y),mem_product.mpr ⟨hx,hy⟩,?_⟩
      change 2*y-(-x') = z
      omega
    · intro hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      exact mem_add.mpr ⟨2*p.2,mem_image_of_mem _ hy,-p.1,
        by simpa using hx,by dsimp [f]; ring⟩
  have hdecomp : R = S ∪ (R \ S) := by
    ext p
    by_cases hp : p ∈ S
    · simp [hp,hXY hp]
    · simp [hp]
  rw [hfull, hdecomp, image_union]
  have hcard : (R \ S).card = X.card*Y.card-S.card := by
    rw [card_sdiff_of_subset hXY, card_product]
  calc
    (S.image f ∪ (R \ S).image f).card ≤ (S.image f).card + ((R \ S).image f).card :=
      card_union_le _ _
    _ ≤ (S.image f).card + (R \ S).card := Nat.add_le_add_left (card_image_le) _
    _ = _ := by rw [hcard]

/-- Column defect is used inside the quadratic bound; total defect is
charged only when passing to the restricted third projection. -/
theorem column_defect_projection_bound (X Y : Finset ℤ) (S : Finset (ℤ × ℤ)) (δ : ℕ)
    (hXY : S ⊆ X ×ˢ Y)
    (hinj : Set.InjOn (fun p : ℤ × ℤ => p.2-p.1) (S : Set (ℤ × ℤ)))
    (hdefect : ∀ y ∈ Y, X.card ≤ (S.filter (fun p => p.2=y)).card + δ) :
    (X.card-δ) * Y.card^2 ≤
      ((S.image (fun p => 2*p.2-p.1)).card + (X.card*Y.card-S.card))^2 := by
  have h := fiber_projection_bound X Y S (X.card-δ) hXY hinj
    (fun y hy => by have := hdefect y hy; omega)
  exact h.trans (pow_le_pow_left' (projection_deletion_bound X Y S hXY) 2)

/-- The total number of deleted cells always bounds each column defect. -/
theorem column_defect_le_total (X Y : Finset ℤ) (S : Finset (ℤ × ℤ))
    (hXY : S ⊆ X ×ˢ Y) (y : ℤ) (hy : y ∈ Y) :
    X.card ≤ (S.filter (fun p => p.2=y)).card + (X.card*Y.card-S.card) := by
  classical
  let T := X.image (fun x => (x,y))
  have hTcard : T.card = X.card := by
    apply card_image_iff.mpr
    intro a _ b _ he
    exact congrArg Prod.fst he
  have hTsub : T ⊆ S.filter (fun p => p.2=y) ∪ ((X ×ˢ Y) \ S) := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    by_cases hs : (x,y) ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨hs,rfl⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hs⟩)
  have hh := (card_le_card hTsub).trans (card_union_le _ _)
  rw [hTcard, card_sdiff_of_subset hXY, card_product] at hh
  exact hh

/-- Squared integral form of the previous total-hole bound. -/
theorem total_defect_projection_bound (X Y : Finset ℤ) (S : Finset (ℤ × ℤ))
    (hXY : S ⊆ X ×ˢ Y)
    (hinj : Set.InjOn (fun p : ℤ × ℤ => p.2-p.1) (S : Set (ℤ × ℤ))) :
    (X.card-(X.card*Y.card-S.card)) * Y.card^2 ≤
      ((S.image (fun p => 2*p.2-p.1)).card + (X.card*Y.card-S.card))^2 := by
  exact column_defect_projection_bound X Y S _ hXY hinj
    (column_defect_le_total X Y S hXY)

def relaxedCells : Finset (ℤ × ℤ) :=
  {(0,1),(0,5),(1,0),(1,1),(1,4),(1,5),(2,0),(2,4),(5,0),(5,1)}

/-- A ten-cell obstruction to a stronger cardinality-only Hall bridge. -/
theorem relaxed_grid_falsifier :
    relaxedCells.card = 10 ∧
    (relaxedCells.image Prod.fst).card = 4 ∧
    (relaxedCells.image Prod.snd).card = 4 ∧
    (relaxedCells.image (fun p => p.2-p.1)).card = 10 ∧
    (relaxedCells.image (fun p => p.1+p.2)).card = 4 := by
  decide

#print axioms fiber_projection_bound
#print axioms projection_deletion_bound
#print axioms column_defect_projection_bound
#print axioms column_defect_le_total
#print axioms total_defect_projection_bound
#print axioms relaxed_grid_falsifier

end Erdos1143.FiberProjection
