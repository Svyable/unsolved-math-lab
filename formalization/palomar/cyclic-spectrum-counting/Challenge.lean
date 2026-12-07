module

public import Mathlib

@[expose] public section

/-!
# CP-2: finite representation count of cyclically presented groups

Statement-only research candidate. Uses the standard Mathlib free and
presented groups, arbitrary word, finite target, and positive covering degree.
The five deliberate theorem stubs are in Challenge, never in Solution.
-/

namespace CyclicCoverSpectrum

def atIndex {n : ℕ} (hn : 0 < n) (i : ℕ) : Fin n :=
  ⟨i % n, Nat.mod_lt _ hn⟩

def shift {k n : ℕ} (hn : 0 < n) (i : ℕ) :
    FreeGroup (Fin k) →* FreeGroup (Fin n) :=
  FreeGroup.lift (fun j => FreeGroup.of (atIndex hn (i+j.val)))

def relators {k n : ℕ} (hn : 0 < n) (W : FreeGroup (Fin k)) :
    Set (FreeGroup (Fin n)) :=
  Set.range fun i : Fin n =>
    FreeGroup.of i * shift hn (i.val+1) W * (shift hn i.val W)⁻¹

abbrev CGroup {k n : ℕ} (hn : 0 < n) (W : FreeGroup (Fin k)) :=
  PresentedGroup (relators hn W)

theorem hom_count_forbidden_block_bound {k n : ℕ} (hn : 0 < n)
    (W : FreeGroup (Fin k)) (Q : Type) [Group Q] [Fintype Q] :
    Nat.card (CGroup hn W →* Q) ≤
      (Fintype.card Q ^ (k+1) - (Fintype.card Q - 1)) ^ (n/(k+1)) *
      Fintype.card Q ^ (n%(k+1)) := by
  sorry

def gen {k n : ℕ} (hn : 0 < n) (W : FreeGroup (Fin k))
    (i : Fin n) : CGroup hn W := PresentedGroup.of i

def orderedProd {Q : Type} [Group Q] (a : ℕ → Q) : ℕ → Q
  | 0 => 1
  | m+1 => orderedProd a m * a m

theorem generator_product_one {k n : ℕ} (hn : 0 < n) (W : FreeGroup (Fin k)) :
    orderedProd (fun i => gen hn W (atIndex hn i)) n = 1 := by
  sorry

theorem hom_count_prefix_bound {k n : ℕ} (hn : 0 < n)
    (W : FreeGroup (Fin k)) (Q : Type) [Group Q] [Fintype Q] :
    Nat.card (CGroup hn W →* Q) ≤ Fintype.card Q ^ (n-1) := by
  sorry

theorem subsingleton_of_periodic_vanishing {k n : ℕ} (hn : 0 < n)
    (W : FreeGroup (Fin k)) (h : shift hn 0 W = 1) :
    Subsingleton (CGroup hn W) := by
  sorry

theorem hom_count_refined_bound {k n : ℕ} (hn : 0 < n)
    (W : FreeGroup (Fin k)) (Q : Type) [Group Q] [Fintype Q] :
    Nat.card (CGroup hn W →* Q) ≤
      (Fintype.card Q ^ (k+1) - (Fintype.card Q - 1)) ^ ((n-1)/(k+1)) *
      Fintype.card Q ^ ((n-1)%(k+1)) := by
  sorry

end CyclicCoverSpectrum
