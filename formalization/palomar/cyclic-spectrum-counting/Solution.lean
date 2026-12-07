module

public import Mathlib

@[expose] public section

/-!
# Counting representations of cyclically presented groups

CP-2 finite inequality. Uses the actual Mathlib FreeGroup and PresentedGroup.
No topology or asymptotic claim is included in this module.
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

def gen {k n : ℕ} (hn : 0 < n) (W : FreeGroup (Fin k))
    (i : Fin n) : CGroup hn W := PresentedGroup.of i

theorem generator_evaluation_injective {k n : ℕ} (hn : 0 < n)
    (W : FreeGroup (Fin k)) (Q : Type) [Group Q] :
    Function.Injective (fun f : CGroup hn W →* Q => fun i : Fin n => f (gen hn W i)) := by
  intro f g h
  apply PresentedGroup.ext
  intro i
  exact congrFun h i

theorem shifted_eval {k n : ℕ} (hn : 0 < n) (W : FreeGroup (Fin k))
    {Q : Type} [Group Q] (f : CGroup hn W →* Q) (i : ℕ) :
    f (PresentedGroup.mk (relators hn W) (shift hn i W)) =
      FreeGroup.lift (fun j : Fin k => f (gen hn W (atIndex hn (i+j.val)))) W := by
  let h := (f.comp (PresentedGroup.mk (relators hn W))).comp (shift (k := k) hn i)
  change h W = _
  apply FreeGroup.lift_unique
  intro j
  simp [h, shift, gen, PresentedGroup.of]

theorem local_relation {k n : ℕ} (hn : 0 < n) (W : FreeGroup (Fin k))
    {Q : Type} [Group Q] (f : CGroup hn W →* Q) (i : Fin n) :
    f (gen hn W i) *
      FreeGroup.lift (fun j : Fin k => f (gen hn W (atIndex hn (i.val+1+j.val)))) W =
      FreeGroup.lift (fun j : Fin k => f (gen hn W (atIndex hn (i.val+j.val)))) W := by
  have h : FreeGroup.of i * shift hn (i.val+1) W * (shift hn i.val W)⁻¹ ∈ relators hn W :=
    ⟨i, rfl⟩
  have he := congrArg f (PresentedGroup.one_of_mem h)
  simp only [map_mul, map_inv, map_one] at he
  have eq := eq_of_mul_inv_eq_one he
  change f (gen hn W i) * f (PresentedGroup.mk (relators hn W) (shift hn (i.val+1) W)) =
    f (PresentedGroup.mk (relators hn W) (shift hn i.val W)) at eq
  rw [shifted_eval, shifted_eval] at eq
  exact eq

/-- The start symbol is forced to be identity if the two adjacent
evaluation tuples are equal. No commutator assumption on W is needed. -/
theorem equal_windows_force_one {k n : ℕ} (hn : 0 < n) (W : FreeGroup (Fin k))
    {Q : Type} [Group Q] (f : CGroup hn W →* Q) (i : Fin n)
    (h : ∀ j : Fin k, f (gen hn W (atIndex hn (i.val+1+j.val))) =
      f (gen hn W (atIndex hn (i.val+j.val)))) :
    f (gen hn W i) = 1 := by
  have he := local_relation hn W f i
  have eq : (fun j : Fin k => f (gen hn W (atIndex hn (i.val+1+j.val)))) =
    (fun j : Fin k => f (gen hn W (atIndex hn (i.val+j.val)))) := funext h
  rw [eq] at he
  exact mul_right_cancel (he.trans (one_mul _).symm)

def Bad {L : ℕ} (Q : Type) [One Q] (v : Fin L → Q) : Prop :=
  ∃ x : {x : Q // x ≠ 1}, v = fun _ => x.val

abbrev Good (L : ℕ) (Q : Type) [One Q] :=
  {v : Fin L → Q // ¬ Bad Q v}

theorem good_card (k : ℕ) (Q : Type) [Group Q] [Fintype Q] :
    Nat.card (Good (k+1) Q) = Fintype.card Q ^ (k+1) - (Fintype.card Q - 1) := by
  classical
  let const : {x : Q // x ≠ 1} → (Fin (k+1) → Q) := fun x _ => x.val
  have inj : Function.Injective const := by
    intro x y h
    apply Subtype.ext
    exact congrFun h ⟨0, Nat.zero_lt_succ k⟩
  have hbad : Fintype.card {v : Fin (k+1) → Q // Bad Q v} =
      Fintype.card {x : Q // x ≠ 1} := by
    let e : {x : Q // x ≠ 1} ≃ {v : Fin (k+1) → Q // Bad Q v} :=
      Equiv.ofBijective (fun x => ⟨const x, x, rfl⟩) ⟨
        fun x y h => inj (congrArg Subtype.val h),
        fun ⟨v,hv⟩ => by
          obtain ⟨x,hx⟩ := hv
          exact ⟨x, Subtype.ext hx.symm⟩⟩
    exact (Fintype.card_congr e).symm
  have hne : Fintype.card {x : Q // x ≠ 1} = Fintype.card Q - 1 := by
    rw [Fintype.card_subtype_compl (fun x : Q => x = 1), Fintype.card_subtype_eq]
  rw [Nat.card_eq_fintype_card]
  change Fintype.card {v : Fin (k+1) → Q // ¬ Bad Q v} = _
  rw [Fintype.card_subtype_compl, hbad, hne, Fintype.card_pi_const]

def blockIndex {m r k : ℕ} (i : Fin m) (j : Fin (k+1)) :
    Fin (m*(k+1)+r) :=
  ⟨i.val*(k+1)+j.val, by
    have h1 : i.val*(k+1)+j.val < (i.val+1)*(k+1) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have h2 : (i.val+1)*(k+1) ≤ m*(k+1) :=
      Nat.mul_le_mul_right (k+1) (Nat.succ_le_of_lt i.isLt)
    exact lt_of_lt_of_le h1 (le_trans h2 (Nat.le_add_right _ _))⟩

def tailIndex {m r k : ℕ} (j : Fin r) : Fin (m*(k+1)+r) :=
  ⟨m*(k+1)+j.val, by have := j.isLt; omega⟩

theorem block_good {k m r : ℕ} (hn : 0 < m*(k+1)+r)
    (W : FreeGroup (Fin k)) {Q : Type} [Group Q]
    (f : CGroup hn W →* Q) (i : Fin m) :
    ¬ Bad Q (fun j => f (gen hn W (blockIndex (r := r) i j))) := by
  intro h
  obtain ⟨x,hx⟩ := h
  let s := blockIndex (r := r) i ⟨0, Nat.zero_lt_succ k⟩
  have h0 : f (gen hn W s) = x.val := congrFun hx ⟨0, Nat.zero_lt_succ k⟩
  have hw : ∀ j : Fin k, f (gen hn W (atIndex hn (s.val+1+j.val))) =
      f (gen hn W (atIndex hn (s.val+j.val))) := by
    intro j
    let j0 : Fin (k+1) := ⟨j.val, by have := j.isLt; omega⟩
    let j1 : Fin (k+1) := ⟨j.val+1, by have := j.isLt; omega⟩
    have e0 : atIndex hn (s.val+j.val) = blockIndex (r := r) i j0 := by
      apply Fin.ext
      change (s.val+j.val) % (m*(k+1)+r) = (blockIndex (r := r) i j0).val
      have e : s.val+j.val = (blockIndex (r := r) i j0).val := by
        simp [s, blockIndex, j0]
      rw [e, Nat.mod_eq_of_lt (blockIndex (r := r) i j0).isLt]
    have e1 : atIndex hn (s.val+1+j.val) = blockIndex (r := r) i j1 := by
      apply Fin.ext
      change (s.val+1+j.val) % (m*(k+1)+r) = (blockIndex (r := r) i j1).val
      have e : s.val+1+j.val = (blockIndex (r := r) i j1).val := by
        simp [s, blockIndex, j1, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      rw [e, Nat.mod_eq_of_lt (blockIndex (r := r) i j1).isLt]
    rw [e0,e1]
    exact (congrFun hx j1).trans (congrFun hx j0).symm
  exact x.property (h0.symm.trans (equal_windows_force_one hn W f s hw))

def encode {k m r : ℕ} (hn : 0 < m*(k+1)+r) (W : FreeGroup (Fin k))
    {Q : Type} [Group Q] (f : CGroup hn W →* Q) :
    (Fin m → Good (k+1) Q) × (Fin r → Q) :=
  (fun i => ⟨fun j => f (gen hn W (blockIndex (r := r) i j)), block_good hn W f i⟩,
    fun j => f (gen hn W (tailIndex (m := m) (k := k) j)))

theorem encode_injective {k m r : ℕ} (hn : 0 < m*(k+1)+r)
    (W : FreeGroup (Fin k)) (Q : Type) [Group Q] :
    Function.Injective (encode hn W : (CGroup hn W →* Q) →
      (Fin m → Good (k+1) Q) × (Fin r → Q)) := by
  intro f g h
  apply PresentedGroup.ext
  intro z
  by_cases hz : z.val < m*(k+1)
  · let i : Fin m := ⟨z.val/(k+1), (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ k)).2 hz⟩
    let j : Fin (k+1) := ⟨z.val%(k+1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩
    have ez : blockIndex (r := r) i j = z := by
      apply Fin.ext
      change z.val/(k+1)*(k+1)+z.val%(k+1) = z.val
      have e := Nat.mod_add_div z.val (k+1)
      rw [Nat.mul_comm (k+1) (z.val/(k+1))] at e
      omega
    have hh := congrFun (congrArg Prod.fst h) i
    have hhh := congrFun (congrArg Subtype.val hh) j
    change f (gen hn W (blockIndex (r := r) i j)) =
      g (gen hn W (blockIndex (r := r) i j)) at hhh
    rw [ez] at hhh
    exact hhh
  · let j : Fin r := ⟨z.val-m*(k+1), by have := z.isLt; omega⟩
    have ez : tailIndex (m := m) (k := k) j = z := by
      apply Fin.ext
      change m*(k+1)+(z.val-m*(k+1)) = z.val
      omega
    have hh := congrFun (congrArg Prod.snd h) j
    change f (gen hn W (tailIndex (m := m) (k := k) j)) =
      g (gen hn W (tailIndex (m := m) (k := k) j)) at hh
    rw [ez] at hh
    exact hh

/-- Finite block bound, with the decomposition n=m(k+1)+r explicit.
The representation type is finite by injectivity into generator assignments. -/
theorem hom_count_block_bound {k m r : ℕ} (hn : 0 < m*(k+1)+r)
    (W : FreeGroup (Fin k)) (Q : Type) [Group Q] [Fintype Q] :
    Nat.card (CGroup hn W →* Q) ≤
      (Fintype.card Q ^ (k+1) - (Fintype.card Q - 1)) ^ m * Fintype.card Q ^ r := by
  classical
  letI : Finite (CGroup hn W →* Q) :=
    Finite.of_injective _ (generator_evaluation_injective hn W Q)
  calc
    Nat.card (CGroup hn W →* Q) ≤
        Nat.card ((Fin m → Good (k+1) Q) × (Fin r → Q)) :=
      Nat.card_le_card_of_injective _ (encode_injective hn W Q)
    _ = _ := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
        good_card, Nat.card_eq_fintype_card]

/-- CP-2: the finite forbidden-block inequality for actual group homomorphisms. -/
theorem hom_count_forbidden_block_bound {k n : ℕ} (hn : 0 < n)
    (W : FreeGroup (Fin k)) (Q : Type) [Group Q] [Fintype Q] :
    Nat.card (CGroup hn W →* Q) ≤
      (Fintype.card Q ^ (k+1) - (Fintype.card Q - 1)) ^ (n/(k+1)) *
      Fintype.card Q ^ (n%(k+1)) := by
  have e : n/(k+1)*(k+1)+n%(k+1) = n := by
    have h := Nat.mod_add_div n (k+1)
    rw [Nat.mul_comm (k+1) (n/(k+1))] at h
    omega
  let m := n/(k+1)
  let r := n%(k+1)
  have aux : ∀ (N : ℕ) (hN : 0 < N), N = m*(k+1)+r →
      Nat.card (CGroup hN W →* Q) ≤
        (Fintype.card Q ^ (k+1) - (Fintype.card Q - 1)) ^ m *
        Fintype.card Q ^ r := by
    intro N hN hEq
    subst N
    exact hom_count_block_bound hN W Q
  exact aux n hn e.symm

#print axioms generator_evaluation_injective
#print axioms local_relation
#print axioms equal_windows_force_one
#print axioms good_card
#print axioms encode_injective
#print axioms hom_count_block_bound
#print axioms hom_count_forbidden_block_bound

end CyclicCoverSpectrum
