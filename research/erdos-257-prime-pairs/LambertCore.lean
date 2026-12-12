/-
Core algebraic kernels of twinheterodox, Hexagon 2612.01288
"Every infinite selection of prime pairs gives an irrational Lambert sum".

Core-only Lean (no Mathlib). This formalizes the exact finite/algebraic
steps on which the written proof's compression rests. It does NOT
formalize Green--Tao, the moment lemma, or the irrationality theorem.
Erdős 257 for unrestricted exponent sets remains open.
-/

namespace Erdos257PrimePairs

/-- Outer-array digit projection. A digit choice `z` at a place of type `j`
contributes the pair `(z + R, j*a*z + A*z^2)`; at shift `h` its projected
digit is `h*(z+R) - (j*a*z + A*z^2)`. -/
def digitProj (h a A R j z : Int) : Int :=
  h * (z + R) - (j * a * z + A * z ^ 2)

/-- Early shifts reflect: if `h = k*a + A*e` and the place has type `j = k`,
then `z` and `e - z` have the same projected digit. This is the
compression that makes the early-vector list short. -/
theorem digitProj_reflect (a A R k e z : Int) :
    digitProj (k * a + A * e) a A R k (e - z)
      = digitProj (k * a + A * e) a A R k z := by
  unfold digitProj
  grind

/-- Retained shifts factor: equality of projected digits forces the
displayed product to vanish. If moreover `A ∤ h - j*a` (the retained case
`h ≡ k*a (mod A)`, `k ≠ j`), then `z = z'`: the projection is injective
digit by digit. -/
theorem digitProj_diff (h a A R j z z' : Int) :
    digitProj h a A R j z - digitProj h a A R j z'
      = (z - z') * (h - j * a - A * (z + z')) := by
  unfold digitProj
  grind

theorem digitProj_injective_of_not_dvd
    (h a A R j z z' : Int)
    (hA : ¬ (A ∣ h - j * a))
    (heq : digitProj h a A R j z = digitProj h a A R j z') :
    z = z' := by
  have hdiff := digitProj_diff h a A R j z z'
  rw [heq] at hdiff
  simp only [Int.sub_self] at hdiff
  -- (z - z') * (h - j*a - A*(z+z')) = 0
  rcases Int.mul_eq_zero.mp hdiff.symm with h1 | h2
  · omega
  · exfalso
    apply hA
    -- h - j*a = A * (z + z')
    exact ⟨z + z', by omega⟩

/-- Two-division identity (paper eq. two-divisions), abstract form.
`Fq = Fx - Gx` is deletion of the inner prime; `Gn = Gx + ind` is
adjoining the outer prime to the neighbor count. -/
theorem two_division (Fq Fx Gx Gn ind : Int)
    (hdel : Fq = Fx - Gx) (hadj : Gn = Gx + ind) :
    Fq = Fx - Gn + ind := by
  omega

/-- Inner-array retained digits are strictly increasing for `w ≥ 5`:
`0 < w-4 < 2w-2 < 4w-10 < 5w-8 < 6w-12`. This is the digit separation
behind retained injectivity of the signed inner array. -/
theorem inner_digits_strictMono (w : Int) (hw : 5 ≤ w) :
    0 < w - 4 ∧ w - 4 < 2 * w - 2 ∧ 2 * w - 2 < 4 * w - 10
      ∧ 4 * w - 10 < 5 * w - 8 ∧ 5 * w - 8 < 6 * w - 12 := by
  omega

/-- The saving: `12^g ≤ 16^g`, i.e. `s * 2^{-K} = (12/16)^g ≤ 1` for
`s = 12^g`, `K = 4g`; the ratio tends to zero exponentially, which is
what absorbs the polynomial error terms. -/
theorem saving_le (g : Nat) : 12 ^ g ≤ 16 ^ g := by
  induction g with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    calc 12 ^ (n + 1) = 12 * 12 ^ n := by grind
    _ ≤ 16 * 16 ^ n := Nat.mul_le_mul (by decide) ih
    _ = 16 ^ (n + 1) := by grind

/-- Compression beats row growth: `12 * (3/4)^40 < 1/1000`, in integer
form. With `ℓ = 10K = 40g` outer places of each type and `s = 12^g`
inner rows, `s * (3/4)^ℓ = (12 * (3/4)^40)^g` decays exponentially;
this is why `log |list| / D = o(1)`. -/
theorem compression_factor : 12000 * 3 ^ 40 < 4 ^ 40 := by decide

/-- The bits union bound constant: `2 * (3/4)^4 < 1`, integer form
`2 * 3^4 < 4^4`. (The paper uses `Pr(Q < D/4) ≤ (2^{1/4} * 3/4)^D`.) -/
theorem bits_factor : 2 * 3 ^ 4 < 4 ^ 4 := by decide

end Erdos257PrimePairs

#print axioms Erdos257PrimePairs.digitProj_reflect
#print axioms Erdos257PrimePairs.digitProj_injective_of_not_dvd
#print axioms Erdos257PrimePairs.two_division
#print axioms Erdos257PrimePairs.compression_factor
