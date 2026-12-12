import Lean.Elab.Tactic.Omega

namespace ErdosTriple

theorem divisor_eq_of_lt_twice
    {a b : Nat} (_ha : 0 < a) (hbpos : 0 < b) (hab : a ∣ b)
    (hbound : b < 2 * a) : b = a := by
  obtain ⟨k, hk⟩ := hab
  subst b
  cases k with
  | zero =>
    simp at hbpos
  | succ k =>
    cases k with
    | zero => simp
    | succ t =>
      have htwo : 2 ≤ Nat.succ (Nat.succ t) := by omega
      have hmul : a * 2 ≤ a * Nat.succ (Nat.succ t) :=
        Nat.mul_le_mul_left a htwo
      exact False.elim ((Nat.not_lt_of_ge hmul) (by simpa [Nat.mul_comm] using hbound))

def StrictlySnug (xs : List Nat) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, a < 2*b

def DivAntichain (xs : List Nat) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, a ∣ b → a = b

theorem snug_implies_divisibility_antichain
    (xs : List Nat) (h : StrictlySnug xs) : DivAntichain xs := by
  intro a ha b hb hab
  have hbound := h b hb a ha
  have hap : 0 < a := by omega
  have hbpos : 0 < b := by
    have hs := h a ha b hb
    omega
  exact (divisor_eq_of_lt_twice hap hbpos hab hbound).symm

/-- Sharp endpoint: strict upper bound is necessary. -/
theorem boundary_not_antichain :
    ¬ DivAntichain [1,2] := by
  intro h
  have hc := h 1 (by simp) 2 (by simp) (by decide)
  omega

/- Missing formal bridge for the exact FormalConjectures IsSnug:
   its epsilon/real-cast bound should imply StrictlySnug for epsilon <= 1.
   This standalone core source uses a mathematically equivalent pairwise
   strict inequality, not an assertion that the Mathlib definition has
   already been connected. -/

#print axioms divisor_eq_of_lt_twice
#print axioms snug_implies_divisibility_antichain
#print axioms boundary_not_antichain
end ErdosTriple

namespace Erdos650ScaleThree

/-- The known Hall-pair inequality, specialized to a nine-element
subset, excludes neighborhoods of size at most seven. -/
theorem hall_pair_nine_at_least_eight (g : Nat)
    (h : 6 * 9 ≤ g * (g - 1) + 4) : 8 ≤ g := by
  by_cases hg : 8 ≤ g
  · exact hg
  · have hg7 : g ≤ 7 := by omega
    have hgm : g - 1 ≤ 6 := by omega
    have hprod : g * (g - 1) ≤ 7 * 6 :=
      Nat.mul_le_mul hg7 hgm
    omega

/-
BLOCKED_ERDOS_650_F3_9:
Exact missing lemma:
  Under the original open interval (x, x + 3*N), every nine-element
  A ⊆ {1,...,N} has a full nine-pair divisor matching,
  OR construct an exact counterexample with maximum matching eight.
The Hall-pair inequality proves only minimum matching size >= 8.
The assertion f₃(9) = 9 (or = 8) is NOT present here.
-/

#print axioms hall_pair_nine_at_least_eight
end Erdos650ScaleThree

namespace Erdos1005WXZ

def exceptions : List Nat :=
  [7, 9, 11, 15, 19, 23, 25, 27, 31, 35, 39, 49, 51, 63, 91]

def vanDoornUpper (n : Nat) : Nat :=
  n / 4 + (if n % 4 == 0 then 1 else if n % 4 == 3 then 4 else 2)

def correction (n : Nat) : Nat :=
  if n == 15 || n == 27 then 2
  else if exceptions.contains n then 1 else 0

def expected (n : Nat) : Nat :=
  vanDoornUpper n - correction n

theorem expected_sample :
    expected 4 = 2 ∧ expected 7 = 4 ∧ expected 15 = 5 ∧
    expected 27 = 8 ∧ expected 92 = 24 := by
  decide

/-
BLOCKED_ERDOS_1005_WXZ_ALL_N:
Exact missing theorem:
  ∀ n : Nat, 4 ≤ n → FareyInterveningMinimum n = expected n
where FareyInterveningMinimum computes the minimum number of
intervening Farey fractions whose numerator and denominator differences
have opposite signs, from the actual sorted reduced Farey sequence.
Neither the global analytic inequality for n >= 5504798 nor the
verified finite computation for all 4 <= n < 5504798 has been
formalized in this file. The definition 'expected' is only the
Wang-Xie-Zhao claimed RHS; no circular definition of the LHS.
-/

#print axioms expected_sample
end Erdos1005WXZ

namespace ErdosTriple

/-- The order-theoretic content of the epsilon <= 1 snug condition:
all entries are at least an actual minimum and strictly below twice it. -/
def SnugAtMostOne (xs : List Nat) : Prop :=
  ∃ m : Nat, m ∈ xs ∧ (∀ a ∈ xs, m ≤ a) ∧
    (∀ a ∈ xs, a < 2*m)

theorem snug_at_most_one_antichain (xs : List Nat)
    (h : SnugAtMostOne xs) : DivAntichain xs := by
  obtain ⟨m, hm, hmin, hmax⟩ := h
  apply snug_implies_divisibility_antichain
  intro a ha b hb
  have hupper := hmax a ha
  have hlower := hmin b hb
  have hdouble : 2*m ≤ 2*b := Nat.mul_le_mul_left 2 hlower
  omega

#print axioms snug_at_most_one_antichain
end ErdosTriple

namespace ErdosTriple

/-- Exact integer encoding of 0 ≤ ε = num/den ≤ 1.
The test den*a < (den+num)*m is the cross-multiplied
strict snug inequality, with no real-cast rounding. -/
def RationalSnug (num den : Nat) (xs : List Nat) : Prop :=
  0 < den ∧ num ≤ den ∧
    ∃ m : Nat, m ∈ xs ∧
      (∀ a ∈ xs, m ≤ a) ∧
      (∀ a ∈ xs, den*a < (den+num)*m)

theorem rational_snug_implies_antichain
    (num den : Nat) (xs : List Nat)
    (h : RationalSnug num den xs) :
    DivAntichain xs := by
  obtain ⟨hden, hnum, m, hm, hmin, hsnug⟩ := h
  apply snug_at_most_one_antichain
  refine ⟨m, hm, hmin, ?_⟩
  intro a ha
  have hlt := hsnug a ha
  have hcoeff : den + num ≤ 2*den := by omega
  have hupper : (den+num)*m ≤ (2*den)*m :=
    Nat.mul_le_mul_right m hcoeff
  have hlt' : den*a < den*(2*m) := by
    calc
      den*a < (den+num)*m := hlt
      _ ≤ (2*den)*m := hupper
      _ = den*(2*m) := by simp [Nat.mul_comm, Nat.mul_left_comm]
  by_cases hrev : 2*m ≤ a
  · have hmul : den*(2*m) ≤ den*a := Nat.mul_le_mul_left den hrev
    omega
  · omega

#print axioms rational_snug_implies_antichain
end ErdosTriple

namespace Erdos650ScaleThree

/-- Exact threshold of the given Hall-pair inequality on 0..9.
This certifies the Hall neighborhood condition for every subfamily of
size at most eight, leaving only the full nine-element family. -/
theorem hall_pair_threshold_up_to_nine
    (s g : Nat) (hs : s ≤ 9)
    (h : 6*s ≤ g*(g-1)+4) :
    min s 8 ≤ g := by
  by_cases hg : 8 ≤ g
  · exact Nat.le_trans (Nat.min_le_right s 8) hg
  · have hg8 : g < 8 := by omega
    have hs10 : s < 10 := by omega
    have finite :
        ∀ (s : Fin 10) (g : Fin 8),
          6*s.val ≤ g.val*(g.val-1)+4 →
          min s.val 8 ≤ g.val := by decide
    exact finite ⟨s,hs10⟩ ⟨g,hg8⟩ h

#print axioms hall_pair_threshold_up_to_nine
end Erdos650ScaleThree

namespace Erdos650ScaleThree

/-- The Hall-pair quadratic bound alone leaves the ninth
neighbor unforced. Any complete proof of f₃(9) = 9 must use
an additional property of arithmetic neighborhoods. -/
theorem hall_pair_nine_gap_witness :
    ∃ g : Nat, 6*9 ≤ g*(g-1)+4 ∧ g < 9 := by
  exact ⟨8, by decide, by decide⟩

#print axioms hall_pair_nine_gap_witness
end Erdos650ScaleThree

/-
EXACT OUTSTANDING TARGETS (NOT PROMOTED TO THEOREMS):

Erdos650.f₃(9):
  The quadratic Hall-pair bound closes all subsets of size ≤ 8.
  The full nine-element Hall condition is not obtained.
  The possible eight-neighbor configuration needs exclusion
  or an explicit admissible counterexample.

Erdos1005.WangXieZhao:
  Need actual Farey f(n) independently defined and the all-n
  equality with Erdos1005WXZ.expected, including finite range
  and large-n analytic theorem.

Erdos123.IsSnug:
  The exact cross-multiplied rational epsilon version is certified
  by ErdosTriple.rational_snug_implies_antichain.
  The bridge into FormalConjectures' Real-valued IsSnug Finset
  is not built here.
-/

namespace Erdos1005WXZ

/-- A reduced Farey fraction as numerator and positive denominator. -/
def farey (n : Nat) : List (Nat × Nat) :=
  (List.range (n+1)).flatMap fun d =>
    (List.range (d+1)).filterMap fun a =>
      if 0 < d && Nat.Coprime a d then some (a,d) else none

/-- Strict comparison of two nonnegative fractions by cross products. -/
def fracLT (x y : Nat × Nat) : Bool :=
  x.1 * y.2 < y.1 * x.2

/-- Numerator and denominator orders disagree for a pair x < y. -/
def discordant (x y : Nat × Nat) : Bool :=
  fracLT x y && x.1 < y.1 && y.2 < x.2

/-- Exactly count the reduced Farey fractions strictly in (x,y). -/
def between (xs : List (Nat × Nat)) (x y : Nat × Nat) : Nat :=
  (xs.filter fun z => fracLT x z && fracLT z y).length

/-- Independent, executable Mayer–Erdős Farey invariant.
For n >= 4 a discordant pair exists; the initial list length
is only a fallback when no discordant pair is present. -/
def fareyMinimum (n : Nat) : Nat := Id.run do
  let xs := farey n
  let mut best := xs.length
  for x in xs do
    for y in xs do
      if discordant x y then
        best := min best (between xs x y)
  return best

#eval (List.range 13).map fun n => (n, fareyMinimum n)
end Erdos1005WXZ

namespace Erdos1005WXZ

theorem farey_four_exact : fareyMinimum 4 = expected 4 := by decide
theorem farey_five_exact : fareyMinimum 5 = expected 5 := by decide
set_option maxRecDepth 8192 in
theorem farey_six_exact : fareyMinimum 6 = expected 6 := by decide
set_option maxRecDepth 8192 in
theorem farey_seven_exact : fareyMinimum 7 = expected 7 := by decide

#print axioms farey_four_exact
#print axioms farey_five_exact
#print axioms farey_six_exact
#print axioms farey_seven_exact

end Erdos1005WXZ

namespace Erdos1005WXZ

set_option maxRecDepth 16384 in
theorem farey_eight_exact : fareyMinimum 8 = expected 8 := by decide
set_option maxRecDepth 16384 in
theorem farey_nine_exact : fareyMinimum 9 = expected 9 := by decide
set_option maxRecDepth 16384 in
theorem farey_ten_exact : fareyMinimum 10 = expected 10 := by decide

#print axioms farey_eight_exact
#print axioms farey_nine_exact
#print axioms farey_ten_exact

end Erdos1005WXZ

namespace Erdos1005WXZ

/-- The executable enumerator is exactly the list of reduced fractions
0 ≤ a/d ≤ 1 with positive denominator d ≤ n. -/
theorem mem_farey_iff (n a d : Nat) :
    (a,d) ∈ farey n ↔
      0 < d ∧ d ≤ n ∧ a ≤ d ∧ Nat.Coprime a d := by
  simp [farey, List.mem_flatMap, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨d', hd', a', ha', ⟨hdpos,hcop⟩, rfl, rfl⟩
    exact ⟨hdpos, by omega, by omega, hcop⟩
  · rintro ⟨hdpos,hd,ha,hcop⟩
    exact ⟨d, by omega, a, by omega, ⟨hdpos,hcop⟩, rfl, rfl⟩

#print axioms mem_farey_iff
end Erdos1005WXZ

namespace Erdos1005WXZ

set_option maxRecDepth 32768 in
theorem farey_eleven_exact : fareyMinimum 11 = expected 11 := by decide
set_option maxRecDepth 32768 in
theorem farey_twelve_exact : fareyMinimum 12 = expected 12 := by decide

#print axioms farey_eleven_exact
#print axioms farey_twelve_exact

end Erdos1005WXZ

namespace Erdos1005WXZ

private theorem filterMap_nodup_of_injective_some
    {α β : Type} [DecidableEq α] [DecidableEq β]
    (xs : List α) (f : α → Option β)
    (hxs : xs.Nodup)
    (hinj : ∀ a b c, f a = some c → f b = some c → a = b) :
    (xs.filterMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hxs
    have htail' := ih htail
    cases hfa : f a with
    | none =>
      simpa [List.filterMap_cons, hfa] using htail'
    | some b =>
      rw [List.filterMap_cons, hfa]
      apply List.nodup_cons.mpr
      constructor
      · intro hmem
        obtain ⟨z, hz, hzval⟩ := List.mem_filterMap.mp hmem
        have haz : a = z := hinj a z b hfa hzval
        exact hnot (haz ▸ hz)
      · exact htail'

private def fareyBlock (d : Nat) : List (Nat × Nat) :=
  (List.range (d+1)).filterMap fun a =>
    if 0 < d && Nat.Coprime a d then some (a,d) else none

private theorem fareyBlock_mem_den (d : Nat) (x : Nat × Nat)
    (hx : x ∈ fareyBlock d) : x.2 = d := by
  simp only [fareyBlock, List.mem_filterMap] at hx
  obtain ⟨a, _, ha⟩ := hx
  split at ha
  · cases ha
    rfl
  · contradiction

private theorem fareyBlock_nodup (d : Nat) :
    (fareyBlock d).Nodup := by
  unfold fareyBlock
  apply filterMap_nodup_of_injective_some
    (List.range (d+1)) _ List.nodup_range
  intro a b c ha hb
  split at ha
  · split at hb
    · have hca : (a,d) = c := Option.some.inj ha
      have hcb : (b,d) = c := Option.some.inj hb
      exact congrArg Prod.fst (hca.trans hcb.symm)
    · contradiction
  · contradiction

#print axioms fareyBlock_mem_den
#print axioms fareyBlock_nodup
end Erdos1005WXZ

namespace Erdos1005WXZ

private theorem fareyBlocks_nodup (ds : List Nat)
    (h : ds.Nodup) : (ds.flatMap fareyBlock).Nodup := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp h
    simp only [List.flatMap_cons]
    apply List.nodup_append.mpr
    refine ⟨fareyBlock_nodup d, ih htail, ?_⟩
    intro x hx y hy hxy
    have xden : x.2 = d := fareyBlock_mem_den d x hx
    obtain ⟨e,he,hye⟩ := List.mem_flatMap.mp hy
    have yden : y.2 = e := fareyBlock_mem_den e y hye
    have hed : e = d := by
      calc
        e = y.2 := yden.symm
        _ = x.2 := congrArg Prod.snd hxy.symm
        _ = d := xden
    exact hnot (hed ▸ he)

/-- Each reduced Farey fraction occurs exactly once in the
executable enumerator, for EVERY order n. -/
theorem farey_nodup (n : Nat) : (farey n).Nodup := by
  change ((List.range (n+1)).flatMap fareyBlock).Nodup
  exact fareyBlocks_nodup _ List.nodup_range

#print axioms farey_nodup
end Erdos1005WXZ
