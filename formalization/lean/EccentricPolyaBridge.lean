import EccentricPolyaTiles
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace EccentricPolya.Analytic
open Trial
noncomputable section

abbrev Coeff (n : Nat) := Fin n → ℝ
variable {E H : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup H] [Module ℝ H]

theorem escape [Module.Finite ℝ H] (P : E →ₗ[ℝ] H)
    (lt : Module.finrank ℝ H < Module.finrank ℝ E) :
    ∃ x, x ≠ 0 ∧ P x = 0 := by
  by_contra h
  apply (not_le.mpr lt)
  apply LinearMap.finrank_le_finrank_of_injective (f := P)
  intro x y eq
  by_contra ne
  exact h ⟨x-y, sub_ne_zero.mpr ne, by rw [map_sub, eq, sub_self]⟩

/-- A list of vectors and a row of signed coefficients. Both operations
truncate at the shorter list, exactly as in the integer checker. -/
def mix : List E → List Z → E
  | u::us, a::as => value a • u + mix us as
  | _, _ => 0

theorem dot_mix (L : E →ₗ[ℝ] ℝ) (us : List E) (row v : List Z)
    (h : row.map value = us.map L) : value (dot row v) = L (mix us v) := by
  induction us generalizing row v with
  | nil =>
    cases row <;> simp [dot, mix, value] at *
  | cons u us ih =>
    cases row with
    | nil => simp at h
    | cons a row =>
      simp only [List.map_cons, List.cons.injEq] at h
      cases v with
      | nil => simp [dot, mix, value]
      | cons b v =>
        have e : value (dot (a::row) (b::v)) =
            value b * value a + value (dot row v) := by
          simp only [dot, value, Nat.cast_add, Nat.cast_mul]
          ring
        rw [e, ih row v h.2, h.1, mix, map_add, map_smul, smul_eq_mul]

abbrev Form (E : Type) [AddCommGroup E] [Module ℝ E] := E →ₗ[ℝ] E →ₗ[ℝ] ℝ

def Represents (B : Form E) (us : List E) (G : Block) : Prop :=
  G.map (List.map value) = us.map fun u => us.map (B u)

theorem entry_mix {B : Form E} {us : List E} {G : Block}
    (rep : Represents B us G) (v w : List Z) :
    value (entry G v w) = B (mix us w) (mix us v) := by
  apply dot_mix (B.flip (mix us v)) us _ w
  suffices ∀ (rows : List E) (g : Block),
      g.map (List.map value) = rows.map (fun u => us.map (B u)) →
      (g.map fun row => dot row v).map value = rows.map (B.flip (mix us v)) from
    this us G rep
  intro rows
  induction rows with
  | nil => intro g h; cases g <;> simp at *
  | cons u rows ih =>
    intro g h
    cases g with
    | nil => simp at h
    | cons a g =>
      simp only [List.map_cons, List.cons.injEq] at h ⊢
      exact ⟨dot_mix (B u) us a v h.1, ih g h.2⟩

def synth (us : List E) (V : Block) : Coeff V.length →ₗ[ℝ] E where
  toFun x := ∑ i : Fin V.length, x i • mix us V[i.val]
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

theorem expand {B : Form E} {us : List E} {G : Block} (rep : Represents B us G)
    (V : Block) (x : Coeff V.length) :
    B (synth us V x) (synth us V x) = ∑ i, ∑ j, form G V i j*x i*x j := by
  change B (∑ i : Fin V.length, x i • mix us V[i.val])
    (∑ j : Fin V.length, x j • mix us V[j.val]) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, map_sum B, LinearMap.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul B, LinearMap.smul_apply, smul_eq_mul, form, entry_mix rep]
  ring

theorem positive {B : Form E} {us : List E} {G V : Block} (rep : Represents B us G)
    (good : Good G V) (x : Coeff V.length) (hx : x ≠ 0) :
    0 < B (synth us V x) (synth us V x) := by
  rw [expand rep]
  apply good.2
  by_contra h
  apply hx
  funext i
  exact Classical.byContradiction fun ne => h ⟨i, ne⟩

theorem reflected (R : E →ₗ[ℝ] E) (us : List E) (σ : ℝ)
    (par : ∀ u ∈ us, R u = σ • u) (V : Block) (x : Coeff V.length) :
    R (synth us V x) = σ • synth us V x := by
  have h : ∀ v : List Z, R (mix us v) = σ • mix us v := by
    induction us with
    | nil => intro v; simp [mix]
    | cons u us ih =>
      intro v
      cases v with
      | nil => simp [mix]
      | cons a v =>
        rw [mix, map_add, map_smul, par u (by simp), ih (fun w hw => par w (by simp [hw])) v,
          smul_add, smul_comm (value a) σ]
  change R (∑ i : Fin V.length, x i • mix us V[i.val]) =
    σ • (∑ i : Fin V.length, x i • mix us V[i.val])
  simp only [map_sum, map_smul, h, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_comm _ _ _

theorem witness {B : Form E} {us vs : List E} {G J V W : Block} {k : Nat}
    (R : E →ₗ[ℝ] E) (inv : ∀ u v, B (R u) (R v) = B u v)
    (ev : ∀ u ∈ us, R u = (1:ℝ) • u) (od : ∀ u ∈ vs, R u = (-1:ℝ) • u)
    (e : Represents B us G) (o : Represents B vs J)
    (g : Good G V) (j : Good J W) (dim : k < V.length + W.length)
    (P : E →ₗ[ℝ] Coeff k) : ∃ u, P u = 0 ∧ 0 < B u u := by
  let T := (synth us V).coprod (synth vs W)
  obtain ⟨⟨x,y⟩, ne, ker⟩ := escape (P.comp T) (by
    simpa only [Coeff, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] using dim)
  let u := synth us V x
  let v := synth vs W y
  refine ⟨u+v, ker, ?_⟩
  have hu : R u = u := by simpa [u] using reflected R us 1 ev V x
  have hv : R v = -v := by simpa [v] using reflected R vs (-1) od W y
  have a := inv u v
  have b := inv v u
  rw [hu, hv, map_neg] at a
  rw [hv, hu, map_neg, LinearMap.neg_apply] at b
  simp only [map_add, LinearMap.add_apply]
  suffices 0 < B u u + B v v by linarith
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun hy => ne (by rw [hx,hy]; rfl)
    simpa [u,v,hx] using positive o j y hy
  by_cases hy : y = 0
  · simpa [u,v,hy] using positive e g x hx
  exact add_pos (positive e g x hx) (positive o j y hy)

/-- Restrict a disk spectral subspace to both pieces. The moment maps
test orthogonality to the first k and F u modes respectively. Energies
and masses are normalized in the same units on the two pieces. -/
structure Split (F : Nat → Nat) (k : Nat) (r μ : ℝ) where
  drum : ∀ t, Coeff (F t) →ₗ[ℝ] Coeff k
  hole : ∀ t u, Coeff (F t) →ₗ[ℝ] Coeff (F u)
  M : ∀ t, Coeff (F t) → ℝ
  N : ∀ t, Coeff (F t) → ℝ
  A : ∀ t, Coeff (F t) → ℝ
  D : ∀ t, Coeff (F t) → ℝ
  mass : ∀ t x, 0 ≤ M t x
  inner : ∀ t x, 0 ≤ N t x
  low : ∀ t x, x ≠ 0 →
    1000000*(A t x + D t x) < 4*(t:ℝ)*(M t x + N t x)
  outerGap : ∀ t x, drum t x = 0 → μ*M t x ≤ A t x
  innerGap : ∀ t u x, hole t u x = 0 → 4*(u:ℝ)*N t x ≤ r^2*(1000000*D t x)

theorem cut {F : Nat → Nat} {k : Nat} {r μ : ℝ} (hr : 0 < r) (S : Split F k r μ)
    (t u : Nat) (scale : r^2*t ≤ (u:ℝ)) (gap : k+F u < F t) :
    1000000*μ < 4*(t:ℝ) := by
  obtain ⟨x,ne,h⟩ := escape ((S.drum t).prod (S.hole t u)) (by
    simpa only [Coeff, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] using gap)
  have a := S.outerGap t x (congrArg Prod.fst h)
  have b := S.innerGap t u x (congrArg Prod.snd h)
  have bound : 4*(t:ℝ)*S.N t x ≤ 1000000*S.D t x := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    linarith only [b, mul_le_mul_of_nonneg_right scale (S.inner t x)]
  apply lt_of_not_ge
  intro bad
  linarith only [S.low t x ne, bound, a, mul_le_mul_of_nonneg_right bad (S.mass t x)]

/-- Centers and radii in units of 1/200000. Both bilinear integrals
include the common factor unit * q^2 relative to area divided by π. -/
abbrev Disks (E : Type) [AddCommGroup E] [Module ℝ E] := ℝ → ℝ → Form E

def Nested (I : Disks E) : Prop :=
  ∀ c a d b : ℝ, 0 ≤ a → |c-d| + a ≤ b → ∀ u, I c a u u ≤ I d b u u

def shell (I : Disks E) (d r : ℝ) := I 0 200000 - I (200000*d) (200000*r)

def lower (M A : Disks E) (s : Cell) : Form E :=
  (4*(s.k:ℝ)) • (M 0 200000 - M (s.a+s.b : ℝ) (2*(s.h:ℝ)+s.b-s.a)) -
  (1-((s.l:ℝ)/100000)^2) • (A 0 200000 - A (s.a+s.b : ℝ) (2*(s.l:ℝ)+s.a-s.b))

/-- Only basis entries are required. Neither trial lists, positivity
certificates, eigenvalues nor a conclusion about the drum occur here. -/
structure BasisData (M A : Disks E) where
  mirror : E →ₗ[ℝ] E
  even : Cell → List E
  odd : Cell → List E
  plus : ∀ s u, u ∈ even s → mirror u = (1:ℝ) • u
  minus : ∀ s u, u ∈ odd s → mirror u = (-1:ℝ) • u
  massSymm : ∀ c a u v, M c a (mirror u) (mirror v) = M c a u v
  energySymm : ∀ c a u v, A c a (mirror u) (mirror v) = A c a u v
  realPart : ∀ s, Valid s → Represents (lower M A s) (even s) (matrix s 0)
  imagPart : ∀ s, Valid s → Represents (lower M A s) (odd s) (matrix s 1)

/-- Orthogonality to k modes implies the Neumann Rayleigh lower bound. -/
structure Gap (M A : Disks E) (k : Nat) (r d μ : ℝ) where
  proj : E →ₗ[ℝ] Coeff k
  energy : ∀ u, proj u = 0 → μ * shell M d r u u ≤ shell A d r u u

theorem variational {M A : Disks E} {k : Nat} {r d μ : ℝ}
    (hr : 0 < r) (small : r < 1) (hd : 0 ≤ d) (inside : d ≤ 1-r)
    (mass : Nested M) (energy : Nested A) (data : BasisData M A)
    (gap : Gap M A k r d μ) : Variational k r d μ := by
  intro s V W valid eq dim lo _ big little g j
  subst k
  have inv : ∀ u v, lower M A s (data.mirror u) (data.mirror v) = lower M A s u v := by
    intro u v
    simp only [lower, LinearMap.sub_apply, LinearMap.smul_apply, data.massSymm, data.energySymm]
  obtain ⟨u,ker,pos⟩ := witness data.mirror inv (data.plus s) (data.minus s)
    (data.realPart s valid) (data.imagPart s valid) g j dim gap.proj
  have outer : |200000*d-0| + 200000*r ≤ 200000 := by
    rw [sub_zero, abs_of_nonneg (by positivity : 0 ≤ 200000*d)]
    linarith
  have hm := mass _ _ _ _ (by positivity : 0 ≤ 200000*r) outer u
  have ma := mass _ _ _ _ (by positivity : 0 ≤ 200000*r) big u
  have rad : 0 ≤ 2*(s.l:ℝ)+s.a-s.b := by
    have lt : s.b < 2*s.l+s.a := by
      have := valid.2.2.2.2.2.1
      omega
    have cast : (s.b:ℝ) < 2*(s.l:ℝ)+s.a := by exact_mod_cast lt
    linarith
  rw [abs_sub_comm] at little
  have ea := energy _ _ _ _ rad little u
  have he := energy _ _ _ _ (by positivity : 0 ≤ 200000*r) outer u
  have p := gap.energy u ker
  simp only [lower, shell, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at p pos
  have weight : 0 ≤ 1-r^2 := by nlinarith
  have boost : 1-r^2 ≤ 1-((s.l:ℝ)/100000)^2 := by
    have z : (s.l:ℝ)/100000 ≤ r := by linarith
    nlinarith [show 0 ≤ (s.l:ℝ)/100000 by positivity]
  apply lt_of_not_ge
  intro bad
  linarith only [pos, mul_le_mul_of_nonneg_left ma (by positivity : 0 ≤ 4*(s.k:ℝ)),
    mul_le_mul_of_nonneg_left ea weight,
    mul_le_mul_of_nonneg_right boost (sub_nonneg.mpr (ea.trans he)),
    mul_le_mul_of_nonneg_left p weight, mul_le_mul_of_nonneg_right bad (sub_nonneg.mpr hm)]

end
end EccentricPolya.Analytic
#print axioms EccentricPolya.Analytic.witness
#print axioms EccentricPolya.Analytic.cut
#print axioms EccentricPolya.Analytic.variational
