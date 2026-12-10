import Mathlib

/-!
# Erdős #1103: small lemmas behind the next-term gap bound

Lean-checked support lemmas for `NEXT-TERM-GAP.md` (Theorem G and its greedy corollary).
They do **not** prove Theorem G (the Bonferroni/sieve step is only written), and they do not
touch the open growth question.

* `odd_of_squarefree_two_mul`: if `2a` is squarefree then `a` is odd.
* `mod_four_eq`: two elements of a set with squarefree sums agree mod 4.
* `two_mul_card_residues_lt`: for a prime `p`, a set with squarefree sums occupies at most
  `(p^2-1)/2` classes mod `p^2` (opposite-pair lemma), stated as `2 * card + 1 ≤ p^2`.
* `exists_free_class`: hence some class mod `p^2` avoids `0` and every `-a`.
* `sqrt_step` / `sqrt_le_of_steps`: the recursion `a' ≤ a + E(1+√a)` gives `√a' ≤ √a + E`,
  which turns the per-step gap bound into the growth bound for the greedy sequence.
-/

namespace Erdos1103Gap

/-- If `2a` is squarefree then `a` is odd. -/
theorem odd_of_squarefree_two_mul {a : ℕ} (h : Squarefree (2 * a)) : Odd a := by
  rcases Nat.even_or_odd a with ⟨b, rfl⟩ | ho
  · exfalso
    have : (2 * 2) ∣ 2 * (b + b) := ⟨b, by ring⟩
    exact absurd (h 2 this) (by decide)
  · exact ho

/-- Elements of a set with squarefree sums (diagonal sums included) agree modulo 4. -/
theorem mod_four_eq {a a' : ℕ} (ha : Squarefree (2 * a)) (ha' : Squarefree (2 * a'))
    (h : Squarefree (a + a')) : a % 4 = a' % 4 := by
  have o1 := odd_of_squarefree_two_mul ha
  have o2 := odd_of_squarefree_two_mul ha'
  have h1 : a % 4 = 1 ∨ a % 4 = 3 := by
    rcases o1 with ⟨t, rfl⟩; omega
  have h2 : a' % 4 = 1 ∨ a' % 4 = 3 := by
    rcases o2 with ⟨t, rfl⟩; omega
  by_contra hne
  have h4 : 2 * 2 ∣ a + a' := by omega
  exact absurd (h 2 h4) (by decide)

/-- Opposite-pair lemma. Let `p` be a prime and `A` a finite set with squarefree sums
(`a + a'` squarefree for all `a, a' ∈ A`, including `a = a'`). Then the residues of `A`
modulo `p^2` are nonzero and contain at most one of each pair `{r, p^2 - r}`, so their number
`r_p(A)` satisfies `2 r_p(A) + 1 ≤ p^2`. -/
theorem two_mul_card_residues_lt {p : ℕ} (hp : p.Prime) (A : Finset ℕ)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, Squarefree (a + a')) :
    2 * (A.image (· % p ^ 2)).card + 1 ≤ p ^ 2 := by
  set q := p ^ 2 with hq
  have hq2 : 2 ≤ p := hp.two_le
  have hqpos : 0 < q := by positivity
  set R := A.image (· % q) with hR
  have hnz : ∀ r ∈ R, r ≠ 0 := by
    intro r hr h0
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.1 hr
    have hdiv : p * p ∣ a + a := by
      have : q ∣ a := Nat.dvd_of_mod_eq_zero h0
      have : q ∣ a + a := dvd_add this this
      simpa [hq, pow_two] using this
    exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hA a haA a haA p hdiv))
  set R' := R.image (fun r => q - r) with hR'
  have hsub : R ∪ R' ⊆ Finset.Ioo 0 q := by
    intro r hr
    rcases Finset.mem_union.1 hr with h | h
    · have := hnz r h
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_Ioo.2 ⟨Nat.pos_of_ne_zero this, Nat.mod_lt _ hqpos⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 h
      have h1 := hnz s hs
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hs
      have := Nat.mod_lt a hqpos
      exact Finset.mem_Ioo.2 ⟨by omega, by omega⟩
  have hdisj : Disjoint R R' := by
    rw [Finset.disjoint_left]
    intro r hr hr'
    obtain ⟨s, hs, hsr⟩ := Finset.mem_image.1 hr'
    obtain ⟨a, haA, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨b, hbA, rfl⟩ := Finset.mem_image.1 hs
    have hlt := Nat.mod_lt b hqpos
    have hsum : a % q + b % q = q := by omega
    have hdvd : q ∣ a + b := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hsum, Nat.mod_self]
    have : p * p ∣ a + b := by simpa [hq, pow_two] using hdvd
    exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hA a haA b hbA p this))
  have hinj : R'.card = R.card := by
    rw [hR']
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hx' : x < q := by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hx; exact Nat.mod_lt _ hqpos
    have hy' : y < q := by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hy; exact Nat.mod_lt _ hqpos
    simp only at hxy; omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hinj, Nat.card_Ioo] at hcard
  omega

/-- Hence, for a prime `p` and a finite set with squarefree sums, some residue class
modulo `p^2` avoids `0` and every `-a` (`a ∈ A`): the forbidden set has at most
`1 + r_p(A) < p^2` elements. This is the CRT input at each small prime. -/
theorem exists_free_class {p : ℕ} (hp : p.Prime) (A : Finset ℕ)
    (hA : ∀ a ∈ A, ∀ a' ∈ A, Squarefree (a + a')) :
    ∃ c < p ^ 2, c ≠ 0 ∧ ∀ a ∈ A, (c + a) % p ^ 2 ≠ 0 := by
  set q := p ^ 2 with hq
  have hqpos : 0 < q := by have := hp.two_le; positivity
  set F : Finset ℕ := insert 0 (A.image (fun a => (q - a % q) % q)) with hF
  have hFcard : F.card < q := by
    have h1 : F.card ≤ (A.image (fun a => (q - a % q) % q)).card + 1 := Finset.card_insert_le _ _
    have h2 : (A.image (fun a => (q - a % q) % q)).card ≤ (A.image (· % q)).card := by
      have : A.image (fun a => (q - a % q) % q) =
          (A.image (· % q)).image (fun r => (q - r) % q) := by
        rw [Finset.image_image]; rfl
      rw [this]; exact Finset.card_image_le
    have h3 := two_mul_card_residues_lt hp A hA
    rw [← hq] at h3
    have h4 : 4 ≤ q := by rw [hq]; nlinarith [hp.two_le]
    omega
  have hex : ∃ c ∈ Finset.range q, c ∉ F := by
    by_contra hcon
    push Not at hcon
    have : Finset.range q ⊆ F := fun c hc => hcon c hc
    have := Finset.card_le_card this
    simp at this; omega
  obtain ⟨c, hcq, hcF⟩ := hex
  have hc : c < q := Finset.mem_range.1 hcq
  refine ⟨c, hc, ?_, ?_⟩
  · intro h0; exact hcF (h0 ▸ Finset.mem_insert_self _ _)
  · intro a haA h
    apply hcF
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.2
    refine ⟨a, haA, ?_⟩
    have ha := Nat.mod_lt a hqpos
    have h' : (c + a % q) % q = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h
    rcases Nat.eq_zero_or_pos (a % q) with h0 | hpos
    · rw [h0, add_zero, Nat.mod_eq_of_lt hc] at h'
      simp [h0, h']
    · have hlt : c + a % q < 2 * q := by omega
      have hcases : c + a % q = q := by
        obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h'
        rcases t with _ | _ | t
        · omega
        · omega
        · nlinarith
      have : q - a % q = c := by omega
      rw [this, Nat.mod_eq_of_lt hc]

/-- One step of the growth recursion: if `E ≥ 1`, `0 ≤ a` and `a' ≤ a + E (1 + √a)`,
then `√a' ≤ √a + E`. -/
theorem sqrt_step {a a' E : ℝ} (ha : 0 ≤ a) (hE : 1 ≤ E)
    (h : a' ≤ a + E * (1 + Real.sqrt a)) :
    Real.sqrt a' ≤ Real.sqrt a + E := by
  have hs := Real.sqrt_nonneg a
  have hsq := Real.sq_sqrt ha
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  nlinarith

/-- Iterating `sqrt_step`: a sequence with `a (n+1) ≤ a n + E n (1 + √(a n))`, `E n ≥ 1`,
satisfies `√(a n) ≤ √(a 0) + ∑_{j<n} E j`. -/
theorem sqrt_le_of_steps (a E : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hE : ∀ n, 1 ≤ E n)
    (h : ∀ n, a (n + 1) ≤ a n + E n * (1 + Real.sqrt (a n))) (n : ℕ) :
    Real.sqrt (a n) ≤ Real.sqrt (a 0) + ∑ j ∈ Finset.range n, E j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have := sqrt_step (ha n) (hE n) (h n)
    linarith

end Erdos1103Gap

#print axioms Erdos1103Gap.odd_of_squarefree_two_mul
#print axioms Erdos1103Gap.mod_four_eq
#print axioms Erdos1103Gap.two_mul_card_residues_lt
#print axioms Erdos1103Gap.exists_free_class
#print axioms Erdos1103Gap.sqrt_step
#print axioms Erdos1103Gap.sqrt_le_of_steps
