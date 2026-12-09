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


/-! ## Closing relation and standard presentation bridges -/

def orderedProd {Q : Type} [Group Q] (a : ℕ → Q) : ℕ → Q
  | 0 => 1
  | m+1 => orderedProd a m * a m

theorem orderedProd_telescopes {Q : Type} [Group Q] (a v : ℕ → Q) (m : ℕ)
    (h : ∀ i < m, a i * v (i+1) = v i) :
    orderedProd a m * v m = v 0 := by
  induction m with
  | zero => simp [orderedProd]
  | succ m ih =>
    change (orderedProd a m * a m) * v (m+1) = v 0
    rw [mul_assoc, h m (by omega)]
    exact ih (fun i hi => h i (by omega))

theorem orderedProd_congr {Q : Type} [Group Q] (a b : ℕ → Q) (m : ℕ)
    (h : ∀ i < m, a i = b i) :
    orderedProd a m = orderedProd b m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change orderedProd a m * a m = orderedProd b m * b m
    rw [ih (fun i hi => h i (by omega)), h m (by omega)]

theorem eval_product_one {k n : ℕ} (hn : 0 < n) (W : FreeGroup (Fin k))
    {Q : Type} [Group Q] (f : CGroup hn W →* Q) :
    orderedProd (fun i => f (gen hn W (atIndex hn i))) n = 1 := by
  let v := fun i : ℕ => FreeGroup.lift
    (fun j : Fin k => f (gen hn W (atIndex hn (i+j.val)))) W
  have h : ∀ i < n, f (gen hn W (atIndex hn i)) * v (i+1) = v i := by
    intro i hi
    have e : (atIndex hn i).val = i := Nat.mod_eq_of_lt hi
    simpa only [v, e] using local_relation hn W f (atIndex hn i)
  have hv : v n = v 0 := by
    have e : (fun j : Fin k => f (gen hn W (atIndex hn (n+j.val)))) =
        (fun j : Fin k => f (gen hn W (atIndex hn (0+j.val)))) := by
      funext j
      have ei : atIndex hn (n+j.val) = atIndex hn (0+j.val) := by
        apply Fin.ext
        change (n+j.val)%n = (0+j.val)%n
        simp [Nat.add_mod]
      rw [ei]
    exact congrArg (fun a : Fin k → Q => FreeGroup.lift a W) e
  have ht := orderedProd_telescopes (fun i => f (gen hn W (atIndex hn i))) v n h
  rw [hv] at ht
  exact mul_right_cancel (ht.trans (one_mul _).symm)

/-- The closing identity holds in the presented group itself. -/
theorem generator_product_one {k n : ℕ} (hn : 0 < n) (W : FreeGroup (Fin k)) :
    orderedProd (fun i => gen hn W (atIndex hn i)) n = 1 := by
  exact eval_product_one hn W (MonoidHom.id (CGroup hn W))

/-- Restriction to the first n-1 distinguished generators is injective. -/
theorem prefix_evaluation_injective {k n : ℕ} (hn : 0 < n)
    (W : FreeGroup (Fin k)) (Q : Type) [Group Q] :
    Function.Injective (fun f : CGroup hn W →* Q =>
      fun i : Fin (n-1) => f (gen hn W (atIndex hn i.val))) := by
  intro f g he
  have hs : ∀ i < n-1, f (gen hn W (atIndex hn i)) = g (gen hn W (atIndex hn i)) :=
    fun i hi => congrFun he ⟨i,hi⟩
  have hp := orderedProd_congr (fun i => f (gen hn W (atIndex hn i)))
    (fun i => g (gen hn W (atIndex hn i))) (n-1) hs
  have hf := eval_product_one hn W f
  have hg := eval_product_one hn W g
  have en : n-1+1 = n := by omega
  have hfp : orderedProd (fun i => f (gen hn W (atIndex hn i))) (n-1) *
      f (gen hn W (atIndex hn (n-1))) = 1 := by
    change orderedProd (fun i => f (gen hn W (atIndex hn i))) (n-1+1) = 1
    rw [en]; exact hf
  have hgp : orderedProd (fun i => g (gen hn W (atIndex hn i))) (n-1) *
      g (gen hn W (atIndex hn (n-1))) = 1 := by
    change orderedProd (fun i => g (gen hn W (atIndex hn i))) (n-1+1) = 1
    rw [en]; exact hg
  have hl : f (gen hn W (atIndex hn (n-1))) = g (gen hn W (atIndex hn (n-1))) := by
    rw [hp] at hfp
    exact mul_left_cancel (hfp.trans hgp.symm)
  apply PresentedGroup.ext
  intro i
  have ei : atIndex hn i.val = i := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  change f (gen hn W i) = g (gen hn W i)
  rw [← ei]
  by_cases hi : i.val < n-1
  · exact hs i.val hi
  · have e : i.val = n-1 := by have := i.isLt; omega
    rw [e]
    exact hl

theorem hom_count_prefix_bound {k n : ℕ} (hn : 0 < n)
    (W : FreeGroup (Fin k)) (Q : Type) [Group Q] [Fintype Q] :
    Nat.card (CGroup hn W →* Q) ≤ Fintype.card Q ^ (n-1) := by
  calc
    _ ≤ Nat.card (Fin (n-1) → Q) :=
      Nat.card_le_card_of_injective _ (prefix_evaluation_injective hn W Q)
    _ = _ := by rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]

/-- Shift factorization through the unshifted residue-identification map. -/
theorem shift_factor {k n : ℕ} (hn : 0 < n) (i : ℕ) :
    shift (k := k) hn i =
      (FreeGroup.lift (fun j : Fin n => FreeGroup.of (atIndex hn (i+j.val)))).comp
        (shift hn 0) := by
  apply FreeGroup.ext_hom
  intro j
  simp only [shift, MonoidHom.comp_apply, FreeGroup.lift_apply_of, atIndex, Nat.zero_add]
  apply congrArg FreeGroup.of
  apply Fin.ext
  exact (Nat.add_mod_mod i j.val n).symm

theorem shift_vanishes {k n : ℕ} (hn : 0 < n) (W : FreeGroup (Fin k))
    (h : shift hn 0 W = 1) (i : ℕ) : shift hn i W = 1 := by
  rw [shift_factor hn i, MonoidHom.comp_apply, h, map_one]

/-- The desired periodic kernel constraint kills the actual presented group,
not merely its finite representations. -/
theorem subsingleton_of_periodic_vanishing {k n : ℕ} (hn : 0 < n)
    (W : FreeGroup (Fin k)) (h : shift hn 0 W = 1) :
    Subsingleton (CGroup hn W) := by
  have hg : ∀ i : Fin n, gen hn W i = 1 := by
    intro i
    have hm : FreeGroup.of i * shift hn (i.val+1) W * (shift hn i.val W)⁻¹ ∈
        relators hn W := ⟨i, rfl⟩
    have he := PresentedGroup.one_of_mem hm
    simpa [shift_vanishes hn W h, gen, PresentedGroup.of] using he
  constructor
  intro a b
  have hx : ∀ x : CGroup hn W, x = 1 := by
    intro x
    have hmem := PresentedGroup.generated_by (relators hn W)
      (⊥ : Subgroup (CGroup hn W)) (fun i => by
        change gen hn W i ∈ (⊥ : Subgroup (CGroup hn W))
        simp [hg]) x
    exact Subgroup.mem_bot.mp hmem
  exact (hx a).trans (hx b).symm

/-- Construct a homomorphism from any satisfying generator assignment. -/
def representationOf {k n : ℕ} (hn : 0 < n) (W : FreeGroup (Fin k))
    {Q : Type} [Group Q] (a : Fin n → Q)
    (h : ∀ i : Fin n, a i *
      FreeGroup.lift (fun j : Fin k => a (atIndex hn (i.val+1+j.val))) W =
      FreeGroup.lift (fun j : Fin k => a (atIndex hn (i.val+j.val))) W) :
    CGroup hn W →* Q := by
  apply PresentedGroup.toGroup (f := a)
  intro z hz
  obtain ⟨i,rfl⟩ := hz
  have ev : ∀ s : ℕ, FreeGroup.lift a (shift hn s W) =
      FreeGroup.lift (fun j : Fin k => a (atIndex hn (s+j.val))) W := by
    intro s
    let f := (FreeGroup.lift a).comp (shift (k := k) hn s)
    change f W = _
    apply FreeGroup.lift_unique
    intro j
    simp [f, shift]
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ev]
  rw [h i, mul_inv_cancel]

theorem representationOf_gen {k n : ℕ} (hn : 0 < n) (W : FreeGroup (Fin k))
    {Q : Type} [Group Q] (a : Fin n → Q)
    (h : ∀ i : Fin n, a i *
      FreeGroup.lift (fun j : Fin k => a (atIndex hn (i.val+1+j.val))) W =
      FreeGroup.lift (fun j : Fin k => a (atIndex hn (i.val+j.val))) W)
    (i : Fin n) : representationOf hn W a h (gen hn W i) = a i := by
  exact PresentedGroup.toGroup.of _

theorem representationOf_surjective {k n : ℕ} (hn : 0 < n) (W : FreeGroup (Fin k))
    {Q : Type} [Group Q] (a : Fin n → Q)
    (h : ∀ i : Fin n, a i *
      FreeGroup.lift (fun j : Fin k => a (atIndex hn (i.val+1+j.val))) W =
      FreeGroup.lift (fun j : Fin k => a (atIndex hn (i.val+j.val))) W)
    (hg : Subgroup.closure (Set.range a) = ⊤) :
    Function.Surjective (representationOf hn W a h) := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← hg]
  apply (Subgroup.closure_le _).2
  rintro _ ⟨i,rfl⟩
  exact ⟨gen hn W i, representationOf_gen hn W a h i⟩

#print axioms generator_product_one
#print axioms prefix_evaluation_injective
#print axioms hom_count_prefix_bound
#print axioms shift_vanishes
#print axioms subsingleton_of_periodic_vanishing
#print axioms representationOf_gen
#print axioms representationOf_surjective


/-! ## Refined n-1 block count -/

/-- A complete interval in the non-wrapped generator prefix is good. -/
theorem interval_good {k n : ℕ} (hn : 0 < n) (W : FreeGroup (Fin k))
    {Q : Type} [Group Q] (f : CGroup hn W →* Q) (s : ℕ) (hs : s+k < n) :
    ¬ Bad Q (fun j : Fin (k+1) => f (gen hn W (atIndex hn (s+j.val)))) := by
  rintro ⟨x,hx⟩
  have h0 : f (gen hn W (atIndex hn s)) = x.val := by
    simpa using congrFun hx (0 : Fin (k+1))
  have es : (atIndex hn s).val = s := Nat.mod_eq_of_lt (by omega)
  have hw : ∀ j : Fin k,
      f (gen hn W (atIndex hn ((atIndex hn s).val+1+j.val))) =
      f (gen hn W (atIndex hn ((atIndex hn s).val+j.val))) := by
    intro j
    let j0 : Fin (k+1) := ⟨j.val, by have := j.isLt; omega⟩
    let j1 : Fin (k+1) := ⟨j.val+1, by have := j.isLt; omega⟩
    have e0 := congrFun hx j0
    have e1 := congrFun hx j1
    rw [es]
    simpa [j0,j1,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using e1.trans e0.symm
  exact x.property (h0.symm.trans (equal_windows_force_one hn W f (atIndex hn s) hw))

def prefixEncode {k m r : ℕ} (hn : 0 < m*(k+1)+r+1) (W : FreeGroup (Fin k))
    {Q : Type} [Group Q] (f : CGroup hn W →* Q) :
    (Fin m → Good (k+1) Q) × (Fin r → Q) :=
  (fun i => ⟨fun j => f (gen hn W (atIndex hn (i.val*(k+1)+j.val))),
    interval_good hn W f (i.val*(k+1)) (by
      have h : i.val*(k+1)+k < (i.val+1)*(k+1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (i.val+1)*(k+1) ≤ m*(k+1) :=
        Nat.mul_le_mul_right (k+1) (Nat.succ_le_of_lt i.isLt)
      omega)⟩,
    fun j => f (gen hn W (atIndex hn (m*(k+1)+j.val))))

theorem prefixEncode_injective {k m r : ℕ} (hn : 0 < m*(k+1)+r+1)
    (W : FreeGroup (Fin k)) (Q : Type) [Group Q] :
    Function.Injective (prefixEncode hn W : (CGroup hn W →* Q) →
      (Fin m → Good (k+1) Q) × (Fin r → Q)) := by
  intro f g h
  apply prefix_evaluation_injective hn W Q
  funext z
  by_cases hz : z.val < m*(k+1)
  · let i : Fin m := ⟨z.val/(k+1), (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ k)).2 hz⟩
    let j : Fin (k+1) := ⟨z.val%(k+1), Nat.mod_lt _ (Nat.zero_lt_succ k)⟩
    have ez : i.val*(k+1)+j.val = z.val := by
      change z.val/(k+1)*(k+1)+z.val%(k+1) = z.val
      have e := Nat.mod_add_div z.val (k+1)
      rw [Nat.mul_comm (k+1) (z.val/(k+1))] at e
      omega
    have hh := congrFun (congrArg Prod.fst h) i
    have hhh := congrFun (congrArg Subtype.val hh) j
    change f (gen hn W (atIndex hn (i.val*(k+1)+j.val))) =
      g (gen hn W (atIndex hn (i.val*(k+1)+j.val))) at hhh
    rw [ez] at hhh
    exact hhh
  · let j : Fin r := ⟨z.val-m*(k+1), by have := z.isLt; omega⟩
    have ez : m*(k+1)+j.val = z.val := by
      change m*(k+1)+(z.val-m*(k+1)) = z.val
      omega
    have hh := congrFun (congrArg Prod.snd h) j
    change f (gen hn W (atIndex hn (m*(k+1)+j.val))) =
      g (gen hn W (atIndex hn (m*(k+1)+j.val))) at hh
    rw [ez] at hh
    exact hh

theorem hom_count_refined_block_bound {k m r : ℕ} (hn : 0 < m*(k+1)+r+1)
    (W : FreeGroup (Fin k)) (Q : Type) [Group Q] [Fintype Q] :
    Nat.card (CGroup hn W →* Q) ≤
      (Fintype.card Q ^ (k+1) - (Fintype.card Q - 1)) ^ m * Fintype.card Q ^ r := by
  classical
  calc
    _ ≤ Nat.card ((Fin m → Good (k+1) Q) × (Fin r → Q)) :=
      Nat.card_le_card_of_injective _ (prefixEncode_injective hn W Q)
    _ = _ := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin,
        good_card, Nat.card_eq_fintype_card]

/-- Refined CP-2: the final generator need not be counted. -/
theorem hom_count_refined_bound {k n : ℕ} (hn : 0 < n)
    (W : FreeGroup (Fin k)) (Q : Type) [Group Q] [Fintype Q] :
    Nat.card (CGroup hn W →* Q) ≤
      (Fintype.card Q ^ (k+1) - (Fintype.card Q - 1)) ^ ((n-1)/(k+1)) *
      Fintype.card Q ^ ((n-1)%(k+1)) := by
  let m := (n-1)/(k+1)
  let r := (n-1)%(k+1)
  have e : m*(k+1)+r+1 = n := by
    have h := Nat.mod_add_div (n-1) (k+1)
    rw [Nat.mul_comm (k+1) ((n-1)/(k+1))] at h
    dsimp [m,r]
    omega
  have aux : ∀ (N : ℕ) (hN : 0 < N), N = m*(k+1)+r+1 →
      Nat.card (CGroup hN W →* Q) ≤
        (Fintype.card Q ^ (k+1) - (Fintype.card Q - 1)) ^ m *
        Fintype.card Q ^ r := by
    intro N hN hEq
    subst N
    exact hom_count_refined_block_bound hN W Q
  exact aux n hn e.symm

#print axioms interval_good
#print axioms prefixEncode_injective
#print axioms hom_count_refined_block_bound
#print axioms hom_count_refined_bound

end CyclicCoverSpectrum
