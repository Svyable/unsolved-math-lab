import Lean.Elab.Tactic.Omega

/-!
# Located excess certificates (Erdős #36 spine)

A *located excess certificate* is finite data

* a profile `o` (for Erdős #36: the overlap counts `o_k` over shifts `k`),
* nonnegative integer weights `w` locating where charge is counted
  (weight `0` at the trivial shift `k = 0` in the uniform instance),
* integer slack values `v` whose squares are the sum-of-squares slack
  supplied by an SOCP / flag-algebra dual certificate, and
* a moment lower bound `S` with `S + Σ vᵢ² ≤ Σ wᵢ oᵢ`.

The theorems below are the unconditional soundness core: any cap `M`
bounding every profile entry satisfies `S + Σ vᵢ² ≤ M * Σ wᵢ`, and the
excess of the profile over any threshold is located at explicit entries.
The moment inequality itself is certificate data: for the uniform #36
instance it is the classical counting identity `Σ o_k = n²` (written proof
and exact finite checker in this directory; the all-`n` counting identity
is not formalized here). No improved #36 constant is claimed.
-/

namespace LocatedExcess

/-- Weighted charge of a profile: `Σ wᵢ oᵢ`, truncated at the shorter list. -/
def dot : List Nat → List Nat → Nat
  | [], _ => 0
  | _, [] => 0
  | w :: ws, o :: os => w * o + dot ws os

/-- Sum-of-squares slack of a list of integer linear-form values. -/
def sumSq : List Int → Int
  | [] => 0
  | v :: vs => v * v + sumSq vs

/-- Located excess over threshold `t`: `Σ (oᵢ - t)₊` (truncated subtraction). -/
def excessSum (t : Nat) : List Nat → Nat
  | [] => 0
  | o :: os => (o - t) + excessSum t os

theorem sumSq_nonneg : ∀ vs : List Int, 0 ≤ sumSq vs
  | [] => by simp [sumSq]
  | v :: vs => by
      have h := sumSq_nonneg vs
      have hv : 0 ≤ v * v := by
        cases v with
        | ofNat k => exact Int.mul_nonneg (Int.ofNat_le.mpr (Nat.zero_le k)) (Int.ofNat_le.mpr (Nat.zero_le k))
        | negSucc k =>
            simp only [Int.negSucc_mul_negSucc]
            exact Int.mul_nonneg (by omega) (by omega)
      simp only [sumSq]
      omega

/-- Weighted averaging: a cap on every entry caps the weighted charge. -/
theorem dot_le_cap_mul_sum (M : Nat) :
    ∀ (w o : List Nat), (∀ x ∈ o, x ≤ M) → dot w o ≤ M * w.sum
  | [], _, _ => by simp [dot]
  | _ :: _, [], _ => by simp [dot]
  | w :: ws, o :: os, h => by
      have ho : o ≤ M := h o (by simp)
      have hrest := dot_le_cap_mul_sum M ws os
        (fun x hx => h x (List.mem_cons_of_mem o hx))
      have hmul : w * o ≤ w * M := Nat.mul_le_mul_left w ho
      simp only [dot, List.sum_cons]
      have hdist : M * (w + ws.sum) = w * M + M * ws.sum := by
        rw [Nat.left_distrib, Nat.mul_comm M w]
      omega

/-- Certificate soundness, with the SOS slack retained: if the moment
inequality `S + Σ vᵢ² ≤ Σ wᵢ oᵢ` holds for the certificate data, then
every cap `M` on the profile satisfies `S + Σ vᵢ² ≤ M * Σ wᵢ`.
In particular a cap with `M * Σ wᵢ < S` is impossible. -/
theorem certificate_sound (w o : List Nat) (vs : List Int) (S M : Nat)
    (hcap : ∀ x ∈ o, x ≤ M)
    (hmoment : S + (sumSq vs).toNat ≤ dot w o) :
    S + (sumSq vs).toNat ≤ M * w.sum :=
  Nat.le_trans hmoment (dot_le_cap_mul_sum M w o hcap)

/-- The excess identity bound: profile mass is threshold mass plus located
excess. Hence excess is positive as soon as mass beats the threshold. -/
theorem sum_le_threshold_add_excess (t : Nat) :
    ∀ o : List Nat, o.sum ≤ t * o.length + excessSum t o
  | [] => by simp [excessSum]
  | o :: os => by
      have h := sum_le_threshold_add_excess t os
      simp only [List.sum_cons, List.length_cons, excessSum]
      have hdist : t * (os.length + 1) = t * os.length + t := by
        rw [Nat.left_distrib, Nat.mul_one]
      omega

/-- Location: positive excess is attained at an explicit profile entry
strictly above the threshold. -/
theorem exists_gt_of_excess_pos (t : Nat) :
    ∀ o : List Nat, 0 < excessSum t o → ∃ x ∈ o, t < x
  | [], h => by simp [excessSum] at h
  | o :: os, h => by
      simp only [excessSum] at h
      by_cases ho : t < o
      · exact ⟨o, by simp, ho⟩
      · have hrest : 0 < excessSum t os := by omega
        obtain ⟨x, hx, htx⟩ := exists_gt_of_excess_pos t os hrest
        exact ⟨x, List.mem_cons_of_mem o hx, htx⟩

/-- Combined location principle: if profile mass beats `t` per entry,
some entry exceeds `t`, and the total located excess is at least the
mass surplus. -/
theorem located_excess_of_mass_surplus (t : Nat) (o : List Nat)
    (h : t * o.length < o.sum) :
    (∃ x ∈ o, t < x) ∧ o.sum ≤ t * o.length + excessSum t o := by
  have hbound := sum_le_threshold_add_excess t o
  have hpos : 0 < excessSum t o := by omega
  exact ⟨exists_gt_of_excess_pos t o hpos, hbound⟩

/-- Uniform-instance arithmetic for Erdős #36: the counting identity
`Σ o_k = n²` over the `4n - 2` nontrivial shifts, fed through
`certificate_sound` with unit weights and zero slack, gives
`n² ≤ M * (4n - 2)`, which forces `n < 4 * M` (the classical `M > n/4`
averaging bound). The counting identity is the named input; it is proved
in writing in the README and checked exactly for small `n` by the
accompanying checker, not formalized for all `n` here. -/
theorem erdos36_averaging_arithmetic (n M : Nat) (hn : 1 ≤ n)
    (h : n * n ≤ M * (4 * n - 2)) : n < 4 * M := by
  cases Nat.lt_or_ge n (4 * M) with
  | inl hlt => exact hlt
  | inr hcon =>
  exfalso
  have hM : 0 < M := by
    cases Nat.eq_zero_or_pos M with
    | inl hM00 =>
        subst hM00
        simp at h
        have hnn : 1 * 1 ≤ n * n := Nat.mul_le_mul hn hn
        omega
    | inr hpos => exact hpos
  have hlt : M * (4 * n - 2) < M * (4 * n) :=
    (Nat.mul_lt_mul_left hM).mpr (by omega)
  have hle : M * (4 * n) ≤ n * n := by
    have step1 : M * (4 * n) = n * (4 * M) := by
      rw [Nat.mul_comm M (4 * n), Nat.mul_assoc, Nat.mul_comm 4 (n * M),
        Nat.mul_assoc, Nat.mul_comm M 4]
    have step2 : n * (4 * M) ≤ n * n := Nat.mul_le_mul_left n hcon
    omega
  omega

/-- Boundary instance `n = 1`, `A = {1}`, `B = {2}`: shifts `-1, 0, 1`,
profile `[1, 0, 0]`, weights `[1, 0, 1]` (trivial shift unweighted). -/
theorem boundary_n1 : dot [1, 0, 1] [1, 0, 0] = 1 ∧ excessSum 0 [1, 0, 0] = 1 := by
  decide

/-- SOS-slack boundary: `S + Σ vᵢ² = 1 + (4 + 1) = 6 = cap * Σ wᵢ`,
equality in `certificate_sound`. -/
theorem sos_boundary :
    (1 : Nat) + (sumSq [2, 1]).toNat = 3 * ([1, 1] : List Nat).sum := by
  decide

end LocatedExcess

#print axioms LocatedExcess.sumSq_nonneg
#print axioms LocatedExcess.dot_le_cap_mul_sum
#print axioms LocatedExcess.certificate_sound
#print axioms LocatedExcess.sum_le_threshold_add_excess
#print axioms LocatedExcess.exists_gt_of_excess_pos
#print axioms LocatedExcess.located_excess_of_mass_surplus
#print axioms LocatedExcess.erdos36_averaging_arithmetic
#print axioms LocatedExcess.boundary_n1
#print axioms LocatedExcess.sos_boundary
