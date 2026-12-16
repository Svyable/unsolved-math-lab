/-
  Erdős Problem 650, Erdős–Selfridge variant: `f (m ^ 2) ≤ 2 * m`.

  Label: classical formalization, no novelty claimed.  This is the
  Erdős–Selfridge upper bound [Er78]/[Er86c], not the exact formula
  `f m = min m ⌈2√m⌉₊` of van Doorn–Li–Tang [VLT26]
  (arXiv:2603.28636), and not the Erdős–Surányi lower-bound variant.

  The definition `f` and the theorem statement are copied verbatim from
  google-deepmind/formal-conjectures
  `FormalConjectures/ErdosProblems/650.lean` (main
  `9c07ad104a66d835e6318480010d5c17f940adec`, fetched 2026-12-11),
  Apache-2.0, where `erdos_650.variants.erdos_selfridge` is a `sorry`
  with no `formal_proof` link.  (`parts.i` there links to
  Woett/Lean-files `ErdosProblem650.lean`, Wouter van Doorn's Lean
  formalization of the exact formula, obtained with Aristotle; that
  repository carries no license file, checked 2026-12-11, so no code
  from it is copied here.)

  Proof (independent formalization of the classical upper-bound
  construction, in the form used for the upper bound in [VLT26]):
  for `m ≥ 2`, put `D = (m^2)!` and choose `M` large avoiding finitely
  many bad residue classes modulo primes `p > m^2` dividing some
  `q + rD` with `0 < |q| < m`, `|r| < m`.  The `m^2` numbers
  `α_{i,j} = M + i + jD` (`1 ≤ i, j ≤ m`) satisfy
  `gcd(α_{i,j}, α_{k,l}) ∣ i - k`: a prime `p > m^2` dividing both is
  bad, hence excluded by the choice of `M`; a prime `p ≤ m^2` has
  `v_p(D) > v_p(i-k)` since `(i-k)^2 ∣ D` and `p ∣ D`.  Generalized
  CRT then gives `x₀` with `α_{i,j} ∣ x₀ - i` for all `i, j`, and in
  the interval `(x₀ - M, x₀ - M + 2N)`, `N = M + m + mD`, the only
  multiples of any `α_{i,j}` are `x₀ - i` and `x₀ + M + jD`: at most
  `2m` distinct values.  The cases `m = 0, 1` follow from `f n ≤ n`.

  Note the definition proved here is the formal-conjectures `f`
  directly (`A ⊆ {1,…,N}`, interval length `2N`, offset `≥ 1`, natural
  `b`); no equivalence with any other formalization's definition
  (e.g. positive `A`, length `2·max A`, arbitrary offset, integer `b`)
  is needed or claimed.
-/
import Mathlib

namespace Erdos650

/--
`f m` is the largest `r` such that whenever `A ⊆ {1, …, N}` has `m` elements, every interval
in `[1, ∞)` of length `2 * N` contains `r` distinct integers `b 0, …, b (r - 1)`, each `b i`
being divisible by some `a i ∈ A`, where `a 0, …, a (r - 1)` are distinct. -/
noncomputable def f (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
    ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
      (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧ (∀ i, a i ∣ b i)}

/-- `0` is always admissible, so the defining set is nonempty. -/
theorem admissible_zero (m : ℕ) :
    0 ∈ {r : ℕ | ∀ N : ℕ, ∀ A ⊆ Finset.Icc 1 N, A.card = m → ∀ x : ℝ, 1 ≤ x →
      ∃ a b : Fin r → ℕ, (Function.Injective a) ∧ (Function.Injective b) ∧
        (∀ i, a i ∈ A) ∧ (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ))) ∧
        (∀ i, a i ∣ b i)} := by
  intro N A _ _ x _
  exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- Trivial bound `f n ≤ n` (the `a i` are distinct elements of an
`n`-element set).  Handles `m = 0, 1` in the main theorem. -/
theorem f_le_card (n : ℕ) : f n ≤ n := by
  apply csSup_le ⟨0, admissible_zero n⟩
  intro r hr
  obtain ⟨a, b, ha_inj, -, haA, -, -⟩ :=
    hr n (Finset.Icc 1 n) (Finset.Subset.refl _) (by simp) 1 le_rfl
  have h := Finset.card_le_card
    (show Finset.image a Finset.univ ⊆ Finset.Icc 1 n from
      Finset.image_subset_iff.mpr fun i _ => haA i)
  rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin,
    Nat.card_Icc] at h
  omega

/-- If some `A ⊆ {1,…,N}` with `|A| = n` and some interval of length
`2N` contain multiples of elements of `A` only inside a set `S`, then
`f n ≤ |S|`. -/
theorem f_le_of_few_multiples {n k N : ℕ} (A : Finset ℕ)
    (hA : A ⊆ Finset.Icc 1 N) (hcard : A.card = n)
    (x : ℝ) (hx : 1 ≤ x) (S : Finset ℕ) (hS : S.card ≤ k)
    (hcontains : ∀ a ∈ A, ∀ b : ℕ, (b : ℝ) ∈ Set.Ioo x (x + 2 * (N : ℝ)) →
      a ∣ b → b ∈ S) :
    f n ≤ k := by
  apply csSup_le ⟨0, admissible_zero n⟩
  intro r hr
  obtain ⟨a, b, -, hb_inj, haA, hbI, hab⟩ := hr N A hA hcard x hx
  have h := Finset.card_le_card
    (show Finset.image b Finset.univ ⊆ S from
      Finset.image_subset_iff.mpr fun i _ => hcontains (a i) (haA i) (b i) (hbI i) (hab i))
  rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- `gcd (lcm x y) m ∣ d` if both `gcd x m ∣ d` and `gcd y m ∣ d`
(distributivity of `gcd` over `lcm`, via factorizations). -/
theorem gcd_lcm_dvd {x y m d : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) (hm : m ≠ 0)
    (hd : d ≠ 0) (h1 : Nat.gcd x m ∣ d) (h2 : Nat.gcd y m ∣ d) :
    Nat.gcd (Nat.lcm x y) m ∣ d := by
  have hgcd : Nat.gcd (Nat.lcm x y) m ≠ 0 :=
    Nat.gcd_ne_zero_left (Nat.lcm_ne_zero hx hy)
  rw [← Nat.factorization_prime_le_iff_dvd hgcd hd]
  intro p hp
  have e1 := (Nat.factorization_prime_le_iff_dvd (Nat.gcd_ne_zero_left hx) hd).mpr h1 p hp
  have e2 := (Nat.factorization_prime_le_iff_dvd (Nat.gcd_ne_zero_left hy) hd).mpr h2 p hp
  rw [Nat.factorization_gcd (Nat.lcm_ne_zero hx hy) hm, Nat.factorization_lcm hx hy]
  rw [Nat.factorization_gcd hx hm] at e1
  rw [Nat.factorization_gcd hy hm] at e2
  simp only [Finsupp.inf_apply, Finsupp.sup_apply] at e1 e2 ⊢
  omega

/-- Finset version of `gcd_lcm_dvd`. -/
theorem gcd_finset_lcm_dvd {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (n : ι → ℕ) (m d : ℕ) (hn : ∀ i ∈ S, n i ≠ 0) (hm : m ≠ 0) (hd : d ≠ 0)
    (h : ∀ i ∈ S, Nat.gcd (n i) m ∣ d) :
    Nat.gcd (S.lcm n) m ∣ d := by
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.lcm_insert]
    exact gcd_lcm_dvd (hn a (Finset.mem_insert_self a S))
      (Finset.lcm_ne_zero_iff.mpr fun i hi => hn i (Finset.mem_insert_of_mem hi))
      hm hd (h a (Finset.mem_insert_self a S))
      (ih (fun i hi => hn i (Finset.mem_insert_of_mem hi))
        (fun i hi => h i (Finset.mem_insert_of_mem hi)))

/-- Generalized CRT over `ℤ`: pairwise-compatible congruences
`x ≡ a i (mod n i)` have a simultaneous solution. -/
theorem exists_int_crt {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (n : ι → ℕ) (a : ι → ℤ) (hn : ∀ i ∈ S, 0 < n i)
    (compat : ∀ i ∈ S, ∀ j ∈ S,
      ((Nat.gcd (n i) (n j) : ℕ) : ℤ) ∣ a i - a j) :
    ∃ x : ℤ, ∀ i ∈ S, ((n i : ℕ) : ℤ) ∣ x - a i := by
  induction S using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert i S hi ih =>
    obtain ⟨x₁, hx₁⟩ := ih (fun j hj => hn j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => compat j (Finset.mem_insert_of_mem hj) k
        (Finset.mem_insert_of_mem hk))
    set L := S.lcm n with hL
    have hLpos : 0 < L := Nat.pos_of_ne_zero
      (Finset.lcm_ne_zero_iff.mpr fun j hj => (hn j (Finset.mem_insert_of_mem hj)).ne')
    have hi_pos : 0 < n i := hn i (Finset.mem_insert_self i S)
    -- `gcd L (n i) ∣ x₁ - a i`, from the pairwise compatibilities.
    have hgcd : ((Nat.gcd L (n i) : ℕ) : ℤ) ∣ x₁ - a i := by
      by_cases hd0 : x₁ - a i = 0
      · simp [hd0]
      · rw [Int.natCast_dvd] 
        apply gcd_finset_lcm_dvd S n (n i) (x₁ - a i).natAbs
          (fun j hj => (hn j (Finset.mem_insert_of_mem hj)).ne') hi_pos.ne'
          (Int.natAbs_ne_zero.mpr hd0)
        intro j hj
        rw [← Int.natCast_dvd]
        have h1 : ((Nat.gcd (n j) (n i) : ℕ) : ℤ) ∣ x₁ - a j :=
          dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (hx₁ j hj)
        have h2 := compat j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self i S)
        convert dvd_add h1 h2 using 1
        ring
    -- Bézout step: adjust `x₁` by a multiple of `L`.
    obtain ⟨u, v, huv⟩ : ∃ u v : ℤ,
        ((Nat.gcd L (n i) : ℕ) : ℤ) = u * L + v * (n i) := by
      refine ⟨Int.gcdA (L : ℤ) (n i), Int.gcdB (L : ℤ) (n i), ?_⟩
      have h := Int.gcd_eq_gcd_ab (L : ℤ) ((n i : ℕ) : ℤ)
      simp only [Int.gcd_natCast_natCast] at h
      rw [h]
      push_cast
      ring
    obtain ⟨c, hc⟩ := hgcd
    refine ⟨x₁ - u * L * c, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjS
    · refine ⟨v * c, ?_⟩
      linear_combination hc + c * huv
    · have hLj : ((n j : ℕ) : ℤ) ∣ (L : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm hjS)
      have h1 : ((n j : ℕ) : ℤ) ∣ x₁ - a j := hx₁ j hjS
      have h2 : ((n j : ℕ) : ℤ) ∣ u * L * c :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hLj u) c
      convert dvd_sub h1 h2 using 1
      ring

/-- For a prime `p > m^2` there is a residue class modulo `p` avoiding
all `-(i + jD)`, `1 ≤ i, j ≤ m` (at most `m^2` forbidden classes). -/
theorem exists_residue_avoid {m D p : ℕ} (hp : p.Prime) (hpm : m ^ 2 < p) :
    ∃ r : ℕ, ∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m →
      ¬ ((p : ℤ) ∣ (r : ℤ) + i + j * D) := by
  letI : NeZero p := ⟨hp.pos.ne'⟩
  set F := Finset.image
    (fun q : Fin m × Fin m => -(((q.1.val + 1 : ℕ) : ZMod p))
      - (((q.2.val + 1) * D : ℕ) : ZMod p)) Finset.univ with hF
  have hcard : F.card ≤ m ^ 2 := by
    calc F.card ≤ Finset.univ.card := Finset.card_image_le
      _ = m ^ 2 := by simp [pow_two]
  have hex : ∃ z : ZMod p, z ∉ F := by
    by_contra hcon
    push Not at hcon
    have huniv : (Finset.univ : Finset (ZMod p)).card = p := by
      rw [Finset.card_univ, ZMod.card p]
    have hsub : (Finset.univ : Finset (ZMod p)) ⊆ F :=
      fun z _ => hcon z
    have := Finset.card_le_card hsub
    omega
  obtain ⟨z, hz⟩ := hex
  refine ⟨z.val, fun i j hi hi' hj hj' hdvd => hz ?_⟩
  have h0 : ((z.val : ℤ) + i + j * D : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((z.val : ℤ) + i + j * D) p).mpr hdvd
  rw [hF]
  apply Finset.mem_image.mpr
  refine ⟨(⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩), Finset.mem_univ _, ?_⟩
  have hi1 : i - 1 + 1 = i := by omega
  have hj1 : j - 1 + 1 = j := by omega
  simp only [hi1, hj1]
  push_cast at h0
  rw [ZMod.natCast_zmod_val] at h0
  linear_combination -h0

/-- Choice of `M`: large, and `p ∤ M + i + jD` for every bad prime
`p > m^2` (dividing some `q + rD`, `0 < |q| < m`, `|r| < m`) and all
`1 ≤ i, j ≤ m`. -/
theorem exists_M {m : ℕ} (hm : 2 ≤ m) :
    ∃ M D : ℕ, D = Nat.factorial (m ^ 2) ∧ 2 * m + 2 * m * D < M ∧
      ∀ p : ℕ, p.Prime → m ^ 2 < p →
        (∃ q r : ℤ, 0 < |q| ∧ |q| < m ∧ |r| < m ∧ (p : ℤ) ∣ q + r * D) →
        ∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m →
          ¬ ((p : ℤ) ∣ (M : ℤ) + i + j * D) := by
  set D := Nat.factorial (m ^ 2) with hD
  have hDm : m < D := by
    have h1 : m < m ^ 2 := by nlinarith
    have h2 : m ^ 2 ≤ Nat.factorial (m ^ 2) := Nat.le_factorial _
    omega
  -- The finite set of bad primes.
  set P := (Finset.range (m + m * D + 1)).filter (fun p =>
    p.Prime ∧ m ^ 2 < p ∧
    ∃ q ∈ Finset.Ioo (-(m : ℤ)) (m : ℤ), ∃ r ∈ Finset.Ioo (-(m : ℤ)) (m : ℤ),
      q ≠ 0 ∧ (p : ℤ) ∣ q + r * D) with hP
  have hres : ∀ p : ℕ, ∃ r : ℕ, p.Prime → m ^ 2 < p →
      ∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m →
        ¬ ((p : ℤ) ∣ (r : ℤ) + i + j * D) := by
    intro p
    by_cases hp : p.Prime ∧ m ^ 2 < p
    · obtain ⟨r, hr⟩ := exists_residue_avoid (D := D) hp.1 hp.2
      exact ⟨r, fun _ _ => hr⟩
    · exact ⟨0, fun hp1 hp2 => absurd ⟨hp1, hp2⟩ hp⟩
  choose r₀ hr₀ using hres
  obtain ⟨M₀, hM₀⟩ := exists_int_crt P id (fun p => (r₀ p : ℤ))
    (fun p hp => (Finset.mem_filter.mp hp).2.1.pos)
    (by
      intro p hp q hq
      have hp' := (Finset.mem_filter.mp hp).2.1
      have hq' := (Finset.mem_filter.mp hq).2.1
      by_cases hpq : p = q
      · subst hpq
        simp
      · have hcop : Nat.Coprime p q := (Nat.coprime_primes hp' hq').mpr hpq
        simp only [id]
        rw [Nat.coprime_iff_gcd_eq_one.mp hcop]
        simp)
  -- Shift `M₀` by a multiple of `∏ p ∈ P, p` to make it large and natural.
  set Prod := ∏ p ∈ P, p with hProd
  have hProd_pos : 0 < Prod :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.1.pos
  set K : ℕ := 2 * m + 2 * m * D + M₀.natAbs + 1 with hK
  set Mint : ℤ := M₀ + K * Prod with hMint
  have hMint_gt : (2 * m + 2 * m * D : ℤ) < Mint := by
    have h1 : (M₀.natAbs : ℤ) ≥ -M₀ := by
      have := Int.neg_natAbs_le M₀
      omega
    have h2 : (K : ℤ) ≤ K * Prod := by
      have hProd1 : (1 : ℤ) ≤ Prod := by exact_mod_cast hProd_pos
      have h := mul_le_mul_of_nonneg_left hProd1 (show (0 : ℤ) ≤ K by positivity)
      simpa using h
    have hK' : (K : ℤ) = 2 * m + 2 * m * D + M₀.natAbs + 1 := by
      rw [hK]; push_cast; ring
    omega
  refine ⟨Mint.toNat, D, rfl, ?_, ?_⟩
  · have hnonneg : 0 ≤ Mint := by
      have : (0 : ℤ) ≤ 2 * m + 2 * m * D := by positivity
      omega
    have hcast : ((Mint.toNat : ℕ) : ℤ) = Mint := Int.toNat_of_nonneg hnonneg
    have : (2 * m + 2 * m * D : ℤ) < Mint.toNat := by rw [hcast]; exact hMint_gt
    exact_mod_cast this
  · intro p hp hpm hbad i j hi hi' hj hj' hdvd
    obtain ⟨q, r, hq0, hqm, hrm, hpdvd⟩ := hbad
    -- `p` is in the bad-prime finset `P`.
    have hqr_ne : q + r * D ≠ 0 := by
      intro hzero
      by_cases hr0 : r = 0
      · simp [hr0] at hzero
        omega
      · have hr1 : (1 : ℤ) ≤ |r| := Int.one_le_abs.mpr hr0
        have hD' : (m : ℤ) < D := by exact_mod_cast hDm
        have : |q| = |r| * D := by
          have hq_eq : q = -(r * D) := by linarith
          rw [hq_eq, abs_neg, abs_mul]
          simp [abs_of_nonneg (show (0 : ℤ) ≤ D by positivity)]
        nlinarith [abs_nonneg q, hqm, hr1, hD',
          mul_le_mul_of_nonneg_right hr1 (show (0 : ℤ) ≤ D by positivity)]
    have hp_lt : p < m + m * D + 1 := by
      have hle : (p : ℤ) ≤ |q + r * D| :=
        Int.le_of_dvd (abs_pos.mpr hqr_ne) (dvd_trans hpdvd (dvd_abs_self _))
      have htri : |q + r * D| ≤ |q| + |r| * D := by
        calc |q + r * D| ≤ |q| + |r * D| := abs_add _ _
          _ = |q| + |r| * D := by
              rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (D : ℤ) by positivity)]
      have hrD : |r| * (D : ℤ) < m * D := by
        apply mul_lt_mul_of_pos_right hrm
        exact_mod_cast (by omega : 0 < D)
      have : (p : ℤ) < m + m * D := by
        push_cast
        linarith [hle, htri, hqm, hrD]
      exact_mod_cast (by omega : (p : ℤ) < m + m * D + 1)
    have hpP : p ∈ P := by
      rw [hP, Finset.mem_filter]
      have hqIoo : q ∈ Finset.Ioo (-(m : ℤ)) (m : ℤ) := by
        rw [Finset.mem_Ioo]
        constructor <;> omega
      have hrIoo : r ∈ Finset.Ioo (-(m : ℤ)) (m : ℤ) := by
        rw [Finset.mem_Ioo]
        constructor <;> omega
      refine ⟨Finset.mem_range.mpr hp_lt, hp, hpm, q, hqIoo, r, hrIoo,
        (abs_pos.mp hq0), hpdvd⟩
    -- `M ≡ r₀ p (mod p)`, so `p ∣ r₀ p + i + jD`, contradicting the choice.
    have hnonneg : 0 ≤ Mint := by
      have : (0 : ℤ) ≤ 2 * m + 2 * m * D := by positivity
      omega
    have hcast : ((Mint.toNat : ℕ) : ℤ) = Mint := Int.toNat_of_nonneg hnonneg
    rw [hcast] at hdvd
    have hpProd : (p : ℤ) ∣ (Prod : ℤ) := by
      exact_mod_cast Finset.dvd_prod_of_mem id hpP
    have hcong : (p : ℤ) ∣ Mint - r₀ p := by
      have h1 := hM₀ p hpP
      simp only [id] at h1
      have h2 : (p : ℤ) ∣ (K : ℤ) * Prod := dvd_mul_of_dvd_right hpProd _
      convert dvd_add h1 h2 using 1
      rw [hMint]
      push_cast
      ring
    have hfinal : (p : ℤ) ∣ (r₀ p : ℤ) + i + j * D := by
      convert dvd_sub hdvd hcong using 1
      push_cast
      ring
    exact hr₀ p hp hpm i j hi hi' hj hj' hfinal

/-- Key gcd estimate: `gcd (M+i+jD) (M+k+lD) ∣ i - k`. -/
theorem gcd_alpha_dvd {m M D : ℕ} (hm : 2 ≤ m) (hD : D = Nat.factorial (m ^ 2))
    (hMav : ∀ p : ℕ, p.Prime → m ^ 2 < p →
      (∃ q r : ℤ, 0 < |q| ∧ |q| < m ∧ |r| < m ∧ (p : ℤ) ∣ q + r * D) →
      ∀ i j : ℕ, 1 ≤ i → i ≤ m → 1 ≤ j → j ≤ m →
        ¬ ((p : ℤ) ∣ (M : ℤ) + i + j * D))
    {i k j l : ℕ} (hi : 1 ≤ i) (hi' : i ≤ m) (hk : 1 ≤ k) (hk' : k ≤ m)
    (hj : 1 ≤ j) (hj' : j ≤ m) (hl : 1 ≤ l) (hl' : l ≤ m) :
    ((Nat.gcd (M + i + j * D) (M + k + l * D) : ℕ) : ℤ) ∣ (i : ℤ) - k := by
  by_cases hik : i = k
  · simp [hik]
  set qnat := ((i : ℤ) - k).natAbs with hqnat
  have hqnat_pos : 0 < qnat := Int.natAbs_pos.mpr (by
    simp only [sub_ne_zero]
    exact_mod_cast hik)
  have hqnat_lt : qnat < m := by
    have h : (qnat : ℤ) < m := by
      rw [hqnat, Int.natCast_natAbs, abs_lt]
      constructor <;> push_cast <;> omega
    exact_mod_cast h
  rw [Int.natCast_dvd]
  have hgcd_ne : Nat.gcd (M + i + j * D) (M + k + l * D) ≠ 0 :=
    Nat.gcd_ne_zero_left (by omega)
  rw [← Nat.factorization_prime_le_iff_dvd hgcd_ne hqnat_pos.ne']
  intro p hp
  by_cases hpm : m ^ 2 < p
  · -- Bad prime: it cannot divide `M + i + jD` at all.
    rw [Nat.factorization_eq_zero_of_not_dvd]
    · exact Nat.zero_le _
    · intro hpg
      have hpα : p ∣ M + i + j * D := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpβ : p ∣ M + k + l * D := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      apply hMav p hp hpm _ i j hi hi' hj hj'
      · refine ⟨(i : ℤ) - k, (j : ℤ) - l, ?_, ?_, ?_, ?_⟩
        · rw [abs_pos, sub_ne_zero]
          exact_mod_cast hik
        · rw [abs_lt]; constructor <;> push_cast <;> omega
        · rw [abs_lt]; constructor <;> push_cast <;> omega
        · have h1 : (p : ℤ) ∣ ((M + i + j * D : ℕ) : ℤ) := by exact_mod_cast hpα
          have h2 : (p : ℤ) ∣ ((M + k + l * D : ℕ) : ℤ) := by exact_mod_cast hpβ
          convert dvd_sub h1 h2 using 1
          push_cast
          ring
      · have : (p : ℤ) ∣ ((M + i + j * D : ℕ) : ℤ) := by exact_mod_cast hpα
        convert this using 1
        push_cast
        ring
  · -- Small prime: `v_p(D) > v_p(i-k)`, so `p^(e+1) ∤ gcd`.
    push Not at hpm
    set e := qnat.factorization p with he
    by_contra hcon
    push Not at hcon
    have hpow_gcd : p ^ (e + 1) ∣ Nat.gcd (M + i + j * D) (M + k + l * D) :=
      (hp.prime.pow_dvd_iff_le_factorization hgcd_ne).mpr hcon
    have hpow_α : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (M : ℤ) + i + j * D := by
      have h : p ^ (e + 1) ∣ M + i + j * D :=
        dvd_trans hpow_gcd (Nat.gcd_dvd_left _ _)
      have h' : ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((M + i + j * D : ℕ) : ℤ) := by
        exact_mod_cast h
      convert h' using 1
      push_cast
      ring
    have hpow_β : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (M : ℤ) + k + l * D := by
      have h : p ^ (e + 1) ∣ M + k + l * D :=
        dvd_trans hpow_gcd (Nat.gcd_dvd_right _ _)
      have h' : ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((M + k + l * D : ℕ) : ℤ) := by
        exact_mod_cast h
      convert h' using 1
      push_cast
      ring
    have hpow_diff : ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((i : ℤ) - k) + ((j : ℤ) - l) * D := by
      convert dvd_sub hpow_α hpow_β using 1
      push_cast
      ring
    -- `p^(e+1) ∣ D`.
    have hpow_D : p ^ (e + 1) ∣ D := by
      rw [hD]
      by_cases he0 : e = 0
      · rw [he0, pow_one]
        exact Nat.dvd_factorial hp.pos hpm
      · have hpe : p ^ e ∣ qnat :=
          (hp.prime.pow_dvd_iff_le_factorization hqnat_pos.ne').mpr le_rfl
        have hp2e : p ^ (2 * e) ∣ qnat ^ 2 := by
          have h := pow_dvd_pow_of_dvd hpe 2
          rwa [← pow_mul, mul_comm e 2] at h
        have hq2 : qnat ^ 2 ∣ Nat.factorial (m ^ 2) := by
          apply Nat.dvd_factorial (by positivity)
          nlinarith [hqnat_lt, hm]
        exact dvd_trans (pow_dvd_pow p (by omega)) (dvd_trans hp2e hq2)
    have hpow_rD : ((p ^ (e + 1) : ℕ) : ℤ) ∣ ((j : ℤ) - l) * D :=
      dvd_mul_of_dvd_right (by exact_mod_cast hpow_D) _
    have hpow_q : ((p ^ (e + 1) : ℕ) : ℤ) ∣ (i : ℤ) - k := by
      convert dvd_sub hpow_diff hpow_rD using 1
      ring
    have hpow_qnat : p ^ (e + 1) ∣ qnat := by
      rw [hqnat, ← Int.natCast_dvd]
      exact hpow_q
    have := (hp.prime.pow_dvd_iff_le_factorization hqnat_pos.ne').mp hpow_qnat
    omega

/-- The grid points `M + (i+1) + (j+1)D` are distinct when `m < D`. -/
theorem alpha_injective {m M D : ℕ} (hDm : m < D) :
    Function.Injective
      (fun q : Fin m × Fin m => M + (q.1.val + 1) + (q.2.val + 1) * D) := by
  intro q q' h
  simp only [] at h
  set i := q.1.val + 1 with hi
  set i' := q'.1.val + 1 with hi'
  set j := q.2.val + 1 with hj
  set j' := q'.2.val + 1 with hj'
  have hi_le : i ≤ m := q.1.isLt
  have hi'_le : i' ≤ m := q'.1.isLt
  have hj_le : j ≤ m := q.2.isLt
  have hj'_le : j' ≤ m := q'.2.isLt
  have hDpos : 0 < D := by omega
  have hii : i = i' := by
    have hdvd : (D : ℤ) ∣ (i : ℤ) - i' := by
      refine ⟨-((j : ℤ) - j'), ?_⟩
      have hZ : ((M + i + j * D : ℕ) : ℤ) = ((M + i' + j' * D : ℕ) : ℤ) := by
        exact_mod_cast h
      push_cast at hZ
      linear_combination hZ
    have hnat : D ∣ ((i : ℤ) - i').natAbs := Int.natCast_dvd.mp hdvd
    by_contra hne
    have hpos : 0 < ((i : ℤ) - i').natAbs := Int.natAbs_pos.mpr (by
      simp only [sub_ne_zero]
      exact_mod_cast hne)
    have hle := Nat.le_of_dvd hpos hnat
    have hlt : ((i : ℤ) - i').natAbs < D := by
      have h : (((i : ℤ) - i').natAbs : ℤ) < D := by
        rw [Int.natCast_natAbs, abs_lt]
        constructor <;> push_cast <;> omega
      exact_mod_cast h
    omega
  have hjj : j = j' := by
    have h2 : j * D = j' * D := by omega
    exact Nat.eq_of_mul_eq_mul_right hDpos h2
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Fin.ext
    omega

/-- Main construction for `m ≥ 2`. -/
theorem f_sq_le_of_ge_two {m : ℕ} (hm : 2 ≤ m) : f (m ^ 2) ≤ 2 * m := by
  obtain ⟨M, D, hD, hM_large, hMav⟩ := exists_M hm
  have hDm : m < D := by
    rw [hD]
    have h1 : m < m ^ 2 := by nlinarith
    have h2 : m ^ 2 ≤ Nat.factorial (m ^ 2) := Nat.le_factorial _
    omega
  set A := Finset.image
    (fun q : Fin m × Fin m => M + (q.1.val + 1) + (q.2.val + 1) * D)
    Finset.univ with hA
  set N := M + m + m * D with hN
  -- CRT point `x₀` with `α_{i,j} ∣ x₀ - i`.
  obtain ⟨x₀, hx₀⟩ := exists_int_crt Finset.univ
    (fun q : Fin m × Fin m => M + (q.1.val + 1) + (q.2.val + 1) * D)
    (fun q : Fin m × Fin m => ((q.1.val + 1 : ℕ) : ℤ))
    (fun q _ => by positivity)
    (by
      intro q _ q' _
      have h := gcd_alpha_dvd hm hD hMav
        (i := q.1.val + 1) (k := q'.1.val + 1)
        (j := q.2.val + 1) (l := q'.2.val + 1)
        (by omega) q.1.isLt (by omega) q'.1.isLt
        (by omega) q.2.isLt (by omega) q'.2.isLt
      exact h)
  -- Shift `x₀` up by a multiple of the lcm so the interval starts at `≥ 1`.
  set L := Finset.univ.lcm
    (fun q : Fin m × Fin m => M + (q.1.val + 1) + (q.2.val + 1) * D) with hL
  have hLpos : 0 < L := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
    fun q _ => by positivity)
  set t : ℕ := M + m + 1 + x₀.natAbs + 1 with ht
  set x₁ : ℤ := x₀ + t * L with hx₁
  have hx₁_gt : (M : ℤ) + m < x₁ := by
    have h1 : (x₀.natAbs : ℤ) ≥ -x₀ := by
      have := Int.neg_natAbs_le x₀
      omega
    have h2 : (t : ℤ) ≤ t * L := by
      have hL1 : (1 : ℤ) ≤ L := by exact_mod_cast hLpos
      have h := mul_le_mul_of_nonneg_left hL1 (show (0 : ℤ) ≤ t by positivity)
      simpa using h
    have ht' : (t : ℤ) = M + m + 1 + x₀.natAbs + 1 := by
      rw [ht]; push_cast; ring
    omega
  have hx₁_dvd : ∀ q : Fin m × Fin m,
      ((M + (q.1.val + 1) + (q.2.val + 1) * D : ℕ) : ℤ) ∣
        x₁ - ((q.1.val + 1 : ℕ) : ℤ) := by
    intro q
    have hαL : ((M + (q.1.val + 1) + (q.2.val + 1) * D : ℕ) : ℤ) ∣ (L : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Finset.dvd_lcm (Finset.mem_univ q))
    have h1 := hx₀ q (Finset.mem_univ q)
    have h2 : ((M + (q.1.val + 1) + (q.2.val + 1) * D : ℕ) : ℤ) ∣ (t : ℤ) * L :=
      dvd_mul_of_dvd_right hαL _
    convert dvd_add h1 h2 using 1
    rw [hx₁]
    push_cast
    ring
  -- The small set of possible multiples.
  set S := Finset.image (fun i : Fin m => (x₁ - (i.val + 1)).toNat) Finset.univ ∪
    Finset.image (fun j : Fin m => (x₁ + M + (j.val + 1) * D).toNat) Finset.univ with hS
  apply f_le_of_few_multiples A _ _ ((x₁ - M : ℤ) : ℝ) _ S _ _
  · -- `A ⊆ Icc 1 N`
    intro a ha
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_Icc]
    constructor
    · omega
    · have h1 : q.1.val + 1 ≤ m := q.1.isLt
      have h2 : (q.2.val + 1) * D ≤ m * D :=
        Nat.mul_le_mul_right D q.2.isLt
      omega
  · -- `|A| = m^2`
    rw [hA, Finset.card_image_of_injective _ (alpha_injective hDm),
      Finset.card_univ]
    simp [pow_two]
  · -- interval starts at `≥ 1`
    have : (1 : ℤ) ≤ x₁ - M := by omega
    exact_mod_cast this
  · -- `|S| ≤ 2m`
    calc S.card ≤ (Finset.image (fun i : Fin m => (x₁ - (i.val + 1)).toNat)
          Finset.univ).card +
          (Finset.image (fun j : Fin m => (x₁ + M + (j.val + 1) * D).toNat)
            Finset.univ).card := Finset.card_union_le _ _
      _ ≤ m + m := by
          gcongr <;> simp [Finset.card_image_le]
      _ = 2 * m := by ring
  · -- every multiple in the interval lies in `S`
    intro a ha b hb hab
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp ha
    set i := q.1.val + 1 with hi
    set j := q.2.val + 1 with hj
    have hi_le : i ≤ m := q.1.isLt
    have hj_le : j ≤ m := q.2.isLt
    obtain ⟨hb_lo, hb_hi⟩ := hb
    -- Bounds in `ℤ`.
    have hb_lo' : x₁ - M < b := by
      have h : (((x₁ - M : ℤ) : ℝ)) < (b : ℝ) := hb_lo
      exact_mod_cast h
    have hb_hi' : (b : ℤ) < x₁ - M + 2 * N := by
      have h : (b : ℝ) < ((x₁ - M : ℤ) : ℝ) + 2 * (N : ℝ) := hb_hi
      have hN' : ((N : ℕ) : ℤ) = M + m + m * D := by rw [hN]; push_cast; ring
      have h' : (b : ℤ) < x₁ - M + 2 * (N : ℤ) := by exact_mod_cast h
      omega
    -- `α ∣ b - (x₁ - i)` and the difference lies in `(-α, 2α)`.
    set α : ℤ := M + i + j * D with hα
    have hαpos : 0 < α := by positivity
    have hdvd : α ∣ (b : ℤ) - (x₁ - i) := by
      have h1 : α ∣ (b : ℤ) := by
        have h : ((M + i + j * D : ℕ) : ℤ) ∣ (b : ℤ) := by exact_mod_cast hab
        convert h using 1
        rw [hα]; push_cast; ring
      have h2 : α ∣ x₁ - i := by
        have h := hx₁_dvd q
        convert h using 1
        · rw [hα, hi, hj]; push_cast; ring
        · rw [hi]; push_cast; ring
      exact dvd_sub h1 h2
    have hjD : (j : ℤ) * D ≤ m * D := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hj_le
    have hdiff_lo : -α < (b : ℤ) - (x₁ - i) := by
      rw [hα]
      have hi1 : (1 : ℤ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
      have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      have hM' : (2 * m + 2 * m * D : ℤ) < M := by exact_mod_cast hM_large
      push_cast at hb_lo' ⊢
      nlinarith [hb_lo', hi1, hjD, hM',
        show (0 : ℤ) ≤ (j : ℤ) * D by positivity]
    have hdiff_hi : (b : ℤ) - (x₁ - i) < 2 * α := by
      rw [hα]
      have hi1 : (i : ℤ) ≤ m := by exact_mod_cast hi_le
      have hM' : (2 * m + 2 * m * D : ℤ) < M := by exact_mod_cast hM_large
      push_cast at hb_hi' ⊢
      nlinarith [hb_hi', hi1, hjD, hM',
        show (0 : ℤ) ≤ (j : ℤ) * D by positivity,
        show (0 : ℤ) ≤ (m : ℤ) * D by positivity]
    obtain ⟨s, hs⟩ := hdvd
    have hs_lo : -1 < s := by
      have h : α * (-1) < α * s := by
        rw [mul_neg, mul_one, ← hs]
        exact hdiff_lo
      exact (mul_lt_mul_left hαpos).mp h
    have hs_hi : s < 2 := by
      have h : α * s < α * 2 := by
        rw [← hs]
        linarith [hdiff_hi]
      exact (mul_lt_mul_left hαpos).mp h
    interval_cases s
    · -- `b = x₁ - i`
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨q.1, Finset.mem_univ _, ?_⟩
      have hb_eq : (b : ℤ) = x₁ - i := by
        have : (b : ℤ) - (x₁ - i) = 0 := by rw [hs]; simp
        linarith
      have hnonneg : 0 ≤ x₁ - (q.1.val + 1 : ℤ) := by
        have hi1 : ((q.1.val + 1 : ℕ) : ℤ) ≤ m := by exact_mod_cast q.1.isLt
        push_cast at hi1 ⊢
        omega
      have htoNat : ((x₁ - (q.1.val + 1 : ℤ)).toNat : ℤ) = b := by
        rw [Int.toNat_of_nonneg hnonneg]
        have hiZ : (i : ℤ) = q.1.val + 1 := by rw [hi]; push_cast; ring
        push_cast
        linarith [hb_eq]
      exact_mod_cast htoNat
    · -- `b = x₁ + M + jD`
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨q.2, Finset.mem_univ _, ?_⟩
      have hb_eq : (b : ℤ) = x₁ + M + j * D := by
        have hdiff : (b : ℤ) - (x₁ - i) = α := by rw [hs]; simp
        rw [hα] at hdiff
        push_cast at hdiff ⊢
        linarith
      have hnonneg : 0 ≤ x₁ + M + (q.2.val + 1 : ℤ) * D := by
        have : (0 : ℤ) ≤ (q.2.val + 1 : ℤ) * D := by positivity
        omega
      have htoNat : ((x₁ + M + (q.2.val + 1 : ℤ) * D).toNat : ℤ) = b := by
        rw [Int.toNat_of_nonneg hnonneg]
        have hjZ : (j : ℤ) = q.2.val + 1 := by rw [hj]; push_cast; ring
        push_cast
        linarith [hb_eq]
      exact_mod_cast htoNat

/--
Erdős and Selfridge proved (see [Er78] and [Er86c]) that `f(m^2) ≤ 2m`, which implies
`f(m) ≤ 2⌈√m⌉` for all `m`.
-/
theorem erdos_650.variants.erdos_selfridge (m : ℕ) : f (m ^ 2) ≤ 2 * m := by
  rcases lt_or_ge m 2 with hm | hm
  · interval_cases m
    · simpa using f_le_card 0
    · have h := f_le_card 1
      norm_num at h ⊢
      omega
  · exact f_sq_le_of_ge_two hm

-- Boundary controls (also covered by the proof above).
example : f (0 ^ 2) ≤ 0 := by simpa using erdos_650.variants.erdos_selfridge 0
example : f (1 ^ 2) ≤ 2 := erdos_650.variants.erdos_selfridge 1
example : f (2 ^ 2) ≤ 4 := erdos_650.variants.erdos_selfridge 2

end Erdos650

#print axioms Erdos650.erdos_650.variants.erdos_selfridge
