import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TenCore

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Erdos650Ten.Transport

/-! Complete transport of #102/#109 to actual real windows.
No certification is inherited from either #109 or FC #39.
The exact statement is a full matching for every A of size at most ten. -/

noncomputable def neighbors (N : ℕ) (x : ℝ) (a : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (⌈x + 3 * (N : ℝ)⌉₊ + 1)).filter
    (fun b => x < (b : ℝ) ∧ (b : ℝ) < x + 3 * N ∧ a ∣ b)

theorem mem_neighbors {N a b : ℕ} {x : ℝ} :
    b ∈ neighbors N x a ↔ x < (b : ℝ) ∧ (b : ℝ) < x + 3 * N ∧ a ∣ b := by
  classical
  unfold neighbors
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    have hc : (b : ℝ) ≤ (⌈x + 3 * (N : ℝ)⌉₊ : ℝ) :=
      (le_of_lt h.2.1).trans (Nat.le_ceil _)
    exact ⟨Nat.lt_succ_of_le (by exact_mod_cast hc), h⟩

noncomputable def previous (y : ℝ) (a : ℕ) : ℕ := ⌊y / (a : ℝ)⌋₊ * a

theorem previous_bounds {y : ℝ} {a : ℕ} (hy : 0 ≤ y) (ha : 0 < a) :
    (previous y a : ℝ) ≤ y ∧ y < (previous y a : ℝ) + a := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hf := Nat.floor_le (div_nonneg hy (le_of_lt haR))
  have hg := Nat.lt_floor_add_one (y / (a : ℝ))
  have h1 := (le_div_iff₀ haR).mp hf
  have h2 := (div_lt_iff₀ haR).mp hg
  unfold previous
  push_cast
  exact ⟨h1, by linarith only [h2, show
    (↑⌊y / (a : ℝ)⌋₊ + 1) * (a : ℝ) =
       (↑⌊y / (a : ℝ)⌋₊ : ℝ) * a + a by ring]⟩

theorem previous_dvd (y : ℝ) (a : ℕ) : a ∣ previous y a := dvd_mul_left a _

/-- Actual neighborhood inequality: no abstract shape is assumed realizable. -/
theorem hall_ten {N : ℕ} {x : ℝ} (hx : 1 ≤ x)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N) (hs : S.card ≤ 10) :
    S.card ≤ (S.biUnion (neighbors N x)).card := by
  classical
  let G := S.biUnion (neighbors N x)
  let L := G.filter (fun z : ℕ => (z : ℝ) ≤ x+N)
  let M := G.filter (fun z : ℕ => x+N < (z : ℝ) ∧ (z : ℝ) ≤ x+2*N)
  let R := G.filter (fun z : ℕ => x+2*N < (z : ℝ))
  let T := S.filter (fun a => a < N)
  let U := S.filter (fun a => ¬ a < N)
  let F (a : ℕ) : ℕ × ℕ := (previous (x+N) a, previous (x+N) a+a)
  let H (a : ℕ) : ℕ × ℕ := (previous (x+2*N) a, previous (x+2*N) a+a)
  have hbounds (a : ℕ) (ha : a ∈ S) : 0 < a ∧ a ≤ N := by
    have hh := Finset.mem_Icc.mp (hS ha)
    omega
  have hGmem (a z : ℕ) (ha : a ∈ S) (hz : x < (z : ℝ))
      (hz' : (z : ℝ) < x+3*N) (hd : a ∣ z) : z ∈ G :=
    Finset.mem_biUnion.mpr ⟨a,ha,mem_neighbors.mpr ⟨hz,hz',hd⟩⟩
  have hlmem (a : ℕ) (ha : a ∈ S) : F a ∈ L ×ˢ M := by
    obtain ⟨hp,hN⟩ := hbounds a ha
    have hpR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have haR : (a : ℝ) ≤ N := by exact_mod_cast hN
    obtain ⟨h₁,h₂⟩ := previous_bounds (y := x+N) (by linarith) hp
    have hd := previous_dvd (x+N) a
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_filter.mpr
      exact ⟨hGmem a _ ha (by linarith) (by linarith) hd,h₁⟩
    · apply Finset.mem_filter.mpr
      refine ⟨hGmem a _ ha ?_ ?_ (dvd_add hd (dvd_refl a)),?_⟩
      · dsimp only [F]; push_cast; linarith
      · dsimp only [F]; push_cast; linarith
      · change x+N < ((previous (x+N) a+a : ℕ) : ℝ) ∧
          ((previous (x+N) a+a : ℕ) : ℝ) ≤ x+2*N
        push_cast
        exact ⟨h₂,by linarith⟩
  have hrmem (a : ℕ) (ha : a ∈ T) : H a ∈ M ×ˢ R := by
    obtain ⟨haS,haN⟩ := Finset.mem_filter.mp ha
    have hp := (hbounds a haS).1
    have hpR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have haR : (a : ℝ) < N := by exact_mod_cast haN
    obtain ⟨h₁,h₂⟩ := previous_bounds (y := x+2*N) (by linarith) hp
    have hd := previous_dvd (x+2*N) a
    apply Finset.mem_product.mpr
    constructor
    · exact Finset.mem_filter.mpr
        ⟨hGmem a _ haS (by linarith) (by linarith) hd,⟨by linarith,h₁⟩⟩
    · apply Finset.mem_filter.mpr
      refine ⟨hGmem a _ haS ?_ ?_ (dvd_add hd (dvd_refl a)),?_⟩
      · dsimp only [H]; push_cast; linarith
      · dsimp only [H]; push_cast; linarith
      · change x+2*N < ((previous (x+2*N) a+a : ℕ) : ℝ)
        push_cast
        exact h₂
  have hFi : Function.Injective F := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change previous (x+N) a = previous (x+N) b at h₁
    change previous (x+N) a+a = previous (x+N) b+b at h₂
    omega
  have hHi : Function.Injective H := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    change previous (x+2*N) a = previous (x+2*N) b at h₁
    change previous (x+2*N) a+a = previous (x+2*N) b+b at h₂
    omega
  have hFsub : S.image F ⊆ L ×ˢ M := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact hlmem a ha
  have hHsub : T.image H ⊆ M ×ˢ R := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact hrmem a ha
  have hleft := Finset.card_le_card hFsub
  have hright := Finset.card_le_card hHsub
  rw [Finset.card_image_of_injective _ hFi,Finset.card_product] at hleft
  rw [Finset.card_image_of_injective _ hHi,Finset.card_product] at hright
  have hU : U.card ≤ 1 := by
    have hsub : U ⊆ ({N} : Finset ℕ) := by
      intro a ha
      obtain ⟨haS,hn⟩ := Finset.mem_filter.mp ha
      have := (hbounds a haS).2
      simp only [Finset.mem_singleton]
      omega
    simpa using Finset.card_le_card hsub
  have hTU : T.card+U.card = S.card := Finset.card_filter_add_card_filter_not _
  have hLM : Disjoint L M := Finset.disjoint_left.mpr (by
    intro z hl hm
    exact (not_lt_of_ge (Finset.mem_filter.mp hl).2) (Finset.mem_filter.mp hm).2.1)
  have hLR : Disjoint (L ∪ M) R := Finset.disjoint_left.mpr (by
    intro z hz hr
    have h := (Finset.mem_filter.mp hr).2
    rcases Finset.mem_union.mp hz with hl | hm
    · have h' := (Finset.mem_filter.mp hl).2
      have hn : (0 : ℝ) ≤ N := by positivity
      linarith
    · exact (not_lt_of_ge (Finset.mem_filter.mp hm).2.2) h)
  have hG : L ∪ M ∪ R = G := by
    ext z
    simp only [L,M,R,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro ((h|h)|h) <;> exact h.1
    · intro hz
      by_cases h₁ : (z : ℝ) ≤ x+N
      · exact Or.inl (Or.inl ⟨hz,h₁⟩)
      · by_cases h₂ : (z : ℝ) ≤ x+2*N
        · exact Or.inl (Or.inr ⟨hz,lt_of_not_ge h₁,h₂⟩)
        · exact Or.inr ⟨hz,lt_of_not_ge h₂⟩
  have hcard : L.card+M.card+R.card = G.card := by
    rw [← hG,Finset.card_union_of_disjoint hLR,Finset.card_union_of_disjoint hLM]
  change S.card ≤ G.card
  by_contra! hdef
  obtain ⟨hsc,hm,hl,hr⟩ :=
    Erdos650Ten.unique_deficiency S.card M.card L.card R.card hs
      (by omega) (by simpa [Nat.mul_comm] using hleft) (by omega)
  have hsurj : S.image F = L ×ˢ M := by
    apply Finset.eq_of_subset_of_card_le hFsub
    rw [Finset.card_product,Finset.card_image_of_injective _ hFi,hsc,hl,hm]
  let le := L.orderEmbOfFin hl
  let me := M.orderEmbOfFin hm
  let re := R.orderEmbOfFin hr
  let u := le 0
  let v := le 1
  let t₁ := me 0
  let t₂ := me 1
  let t₃ := me 2
  let t₄ := me 3
  let t₅ := me 4
  let p := re 0
  let q := re 1
  have huv : u < v := le.strictMono (by decide)
  have ht12 : t₁ < t₂ := me.strictMono (by decide)
  have ht23 : t₂ < t₃ := me.strictMono (by decide)
  have ht34 : t₃ < t₄ := me.strictMono (by decide)
  have ht45 : t₄ < t₅ := me.strictMono (by decide)
  have hpq : p < q := re.strictMono (by decide)
  have hu : u ∈ L := Finset.orderEmbOfFin_mem L hl 0
  have hv : v ∈ L := Finset.orderEmbOfFin_mem L hl 1
  have ht (i : Fin 5) : me i ∈ M := Finset.orderEmbOfFin_mem M hm i
  have hp : p ∈ R := Finset.orderEmbOfFin_mem R hr 0
  have hq : q ∈ R := Finset.orderEmbOfFin_mem R hr 1
  have hv1 : v < t₁ := by
    have h₁ := (Finset.mem_filter.mp hv).2
    have h₂ := (Finset.mem_filter.mp (ht 0)).2.1
    exact_mod_cast (show (v : ℝ) < (t₁ : ℝ) by linarith)
  have ht5p : t₅ < p := by
    have h₁ := (Finset.mem_filter.mp (ht 4)).2.2
    have h₂ := (Finset.mem_filter.mp hp).2
    exact_mod_cast (show (t₅ : ℝ) < (p : ℝ) by linarith)
  have hNine (z : ℕ) (hz : z ∈ G) :
      Erdos650Ten.Nine u v t₁ t₂ t₃ t₄ t₅ p q z := by
    rw [← hG] at hz
    unfold Erdos650Ten.Nine
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · have he : z ∈ Set.range le := by
          rw [show Set.range le = (L : Set ℕ) from Finset.range_orderEmbOfFin L hl]
          exact hz
        obtain ⟨i,hi⟩ := he
        fin_cases i <;> first | exact Or.inl hi.symm | exact Or.inr (Or.inl hi.symm)
      · have he : z ∈ Set.range me := by
          rw [show Set.range me = (M : Set ℕ) from Finset.range_orderEmbOfFin M hm]
          exact hz
        obtain ⟨i,hi⟩ := he
        fin_cases i <;> first
        | exact Or.inr (Or.inr (Or.inl hi.symm))
        | exact Or.inr (Or.inr (Or.inr (Or.inl hi.symm)))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm)))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm))))))
    · have he : z ∈ Set.range re := by
        rw [show Set.range re = (R : Set ℕ) from Finset.range_orderEmbOfFin R hr]
        exact hz
      obtain ⟨i,hi⟩ := he
      fin_cases i <;> first
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi.symm)))))))
  have hpair (w t : ℕ) (hw : w ∈ L) (ht' : t ∈ M) :
      ∃ a ∈ S, t = w+a ∧ a ∣ w := by
    have hmem : (w,t) ∈ S.image F := by
      rw [hsurj]
      exact Finset.mem_product.mpr ⟨hw,ht'⟩
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hmem
    have he₁ := congrArg Prod.fst he
    have he₂ := congrArg Prod.snd he
    change previous (x+N) a = w at he₁
    change previous (x+N) a+a = t at he₂
    refine ⟨a,ha,by omega,?_⟩
    rw [← he₁]
    exact previous_dvd _ _
  -- Strict right boundary: the smaller left point excludes t+a=x+3N.
  have hsucc (w t : ℕ) (hw : w ∈ L) (ht' : t ∈ M) : 2*t-w ∈ G := by
    obtain ⟨a,ha,he,hd⟩ := hpair w t hw ht'
    obtain ⟨hapos,haN⟩ := hbounds a ha
    have haR : (a : ℝ) ≤ N := by exact_mod_cast haN
    have htB := (Finset.mem_filter.mp ht').2
    have hwB := (Finset.mem_filter.mp hw).2
    have heR : (t : ℝ) = (w : ℝ)+a := by exact_mod_cast he
    have hlt : (t : ℝ)+a < x+3*N := by
      by_contra! hbad
      have het : (t : ℝ) = x+2*N := by linarith
      have hea : (a : ℝ) = N := by linarith
      have hew : (w : ℝ) = x+N := by linarith
      have huB := (Finset.mem_filter.mp hu).2
      have hvB := (Finset.mem_filter.mp hv).2
      have huvR : (u : ℝ) < v := by exact_mod_cast huv
      obtain ⟨a',ha',he',_⟩ := hpair u t hu ht'
      have ha'R : (a' : ℝ) ≤ N := by exact_mod_cast (hbounds a' ha').2
      have he'R : (t : ℝ) = (u : ℝ)+a' := by exact_mod_cast he'
      linarith
    have heq : 2*t-w = t+a := by omega
    rw [heq]
    apply hGmem a _ ha
    · push_cast; have h : (0 : ℝ) < a := by exact_mod_cast hapos
      have hn : (0 : ℝ) ≤ N := by positivity
      linarith
    · push_cast; exact hlt
    · rw [he]; exact dvd_add (dvd_add hd (dvd_refl a)) (dvd_refl a)
  have htopv := hNine _ (hsucc v t₅ hv (ht 4))
  have htopu := hNine _ (hsucc u t₅ hu (ht 4))
  have htop : p = 2*t₅-v := by
    unfold Erdos650Ten.Nine at htopv htopu
    omega
  obtain ⟨a,ha,he,hd⟩ := hpair v t₁ hv (ht 0)
  have hthree : v+3*(t₁-v) ∈ G := by
    have hpos := (hbounds a ha).1
    have htwo := hNine _ (hsucc v t₁ hv (ht 0))
    have hfour := hNine _ (hsucc v t₂ hv (ht 1))
    have hnext3 := hNine _ (hsucc v t₃ hv (ht 2))
    have hnext4 := hNine _ (hsucc v t₄ hv (ht 3))
    unfold Erdos650Ten.Nine at htwo hfour hnext3 hnext4
    have e₄ : 2*t₄-v = t₅ := by omega
    have e₃ : 2*t₃-v = t₄ := by omega
    have e₂ : 2*t₂-v = t₃ := by omega
    have e₁ : 2*t₁-v = t₂ := by omega
    have hz₁ : t₂ < v+3*(t₁-v) := by omega
    have hz₂ : v+3*(t₁-v) < t₃ := by omega
    have hltR : (t₂ : ℝ) < (v+3*(t₁-v) : ℕ) := by exact_mod_cast hz₁
    have hgtR : ((v+3*(t₁-v) : ℕ) : ℝ) < t₃ := by exact_mod_cast hz₂
    have ht₂ := (Finset.mem_filter.mp (ht 1)).2
    have ht₃ := (Finset.mem_filter.mp (ht 2)).2
    have hN : (0 : ℝ) < N := by exact_mod_cast
      (show 0 < N by have := (hbounds a ha).2; omega)
    apply hGmem a _ ha (by linarith) (by linarith)
    rw [show t₁-v = a by omega]
    exact dvd_add hd (dvd_mul_left a 3)
  exact Erdos650Ten.saturated_impossible u v t₁ t₂ t₃ t₄ t₅ p q
    huv hv1 ht12 ht23 ht34 ht45 ht5p hpq htop
    (hNine _ (hsucc v t₁ hv (ht 0))) (hNine _ (hsucc v t₂ hv (ht 1)))
    (hNine _ (hsucc v t₃ hv (ht 2))) (hNine _ (hsucc v t₄ hv (ht 3)))
    (hNine _ hthree)

/-- Every real open 3N window supports a full matching of at most ten moduli.
This is the lower-bound half of the exact f3(10)=10 statement. -/
theorem matching_ten {N : ℕ} {x : ℝ} (hx : 1 ≤ x)
    (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (ha : A.card ≤ 10) :
    ∃ f : A → ℕ, Function.Injective f ∧
      ∀ a : A, x < (f a : ℝ) ∧ (f a : ℝ) < x+3*N ∧ a.val ∣ f a := by
  classical
  let t : A → Finset ℕ := fun a => neighbors N x a.val
  have hh (S : Finset A) : S.card ≤ (S.biUnion t).card := by
    let B := S.image Subtype.val
    have hi : Function.Injective (Subtype.val : A → ℕ) := Subtype.val_injective
    have hbc : B.card = S.card := Finset.card_image_of_injective _ hi
    have hbs : B ⊆ Finset.Icc 1 N := by
      intro b hb
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
      exact hA a.property
    have hs : S.card ≤ 10 := by
      calc
        S.card ≤ (Finset.univ : Finset A).card := Finset.card_le_card (Finset.subset_univ S)
        _ = A.card := by simp
        _ ≤ 10 := ha
    have hc := hall_ten hx B hbs (by omega)
    have he : B.biUnion (neighbors N x) = S.biUnion t := by
      ext z
      constructor
      · intro hz
        obtain ⟨b,hb,hz⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
        exact Finset.mem_biUnion.mpr ⟨a,ha,hz⟩
      · intro hz
        obtain ⟨a,ha,hz⟩ := Finset.mem_biUnion.mp hz
        exact Finset.mem_biUnion.mpr ⟨a.val,Finset.mem_image.mpr ⟨a,ha,rfl⟩,hz⟩
    rwa [hbc,he] at hc
  obtain ⟨f,hf,hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hh
  exact ⟨f,hf,fun a => mem_neighbors.mp (hm a)⟩

#print axioms mem_neighbors
#print axioms previous_bounds
#print axioms hall_ten
#print axioms matching_ten

end Erdos650Ten.Transport

namespace Erdos650

/- These definitions match the #99 interface at
4911121d8841980d9af4215ecae12a4990db9c3b.  The proof below uses the
complete real-window theorem above, with no finite-profile hypothesis. -/
def HasMatching (A : Finset ℕ) (x L : ℝ) (r : ℕ) : Prop :=
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧ (∀ i, x < (b i : ℝ) ∧ (b i : ℝ) < x + L) ∧
    (∀ i, a i ∣ b i)

noncomputable def fScale (c : ℝ) (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (c * (N : ℝ)) r}

theorem fScale_three_small (m : ℕ) (hm : m ≤ 10) : fScale 3 m = m := by
  classical
  let C : Set ℕ := {r : ℕ | ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x →
      HasMatching A x (3 * (N : ℝ)) r}
  have hlower : m ∈ C := by
    intro N A hcard hA x hx
    have hsub : A ⊆ Finset.Icc 1 N := fun a ha => Finset.mem_Icc.mpr (hA a ha)
    obtain ⟨f,hf,hfm⟩ :=
      Erdos650Ten.Transport.matching_ten hx A hsub (by omega)
    let e : Fin m ≃ A :=
      (Fintype.equivFinOfCardEq (by simpa using hcard : Fintype.card A = m)).symm
    refine ⟨fun i => (e i).val, fun i => f (e i), ?_,
      hf.comp e.injective, fun i => (e i).property, ?_, ?_⟩
    · intro i j he
      exact e.injective (Subtype.ext he)
    · intro i
      exact ⟨(hfm (e i)).1, (hfm (e i)).2.1⟩
    · intro i
      exact (hfm (e i)).2.2
  have hupper : ∀ r ∈ C, r ≤ m := by
    intro r hr
    obtain ⟨a,b,ha,hb,ham,hbm,hd⟩ :=
      hr m (Finset.Icc 1 m) (by simp)
        (fun a ha => Finset.mem_Icc.mp ha) 1 (by norm_num)
    let a' : Fin r → (Finset.Icc 1 m : Finset ℕ) := fun i => ⟨a i,ham i⟩
    have hinj : Function.Injective a' := fun i j he => ha (congrArg Subtype.val he)
    have hc := Fintype.card_le_of_injective a' hinj
    simpa using hc
  change sSup C = m
  exact le_antisymm (csSup_le ⟨m,hlower⟩ hupper) (le_csSup ⟨m,hupper⟩ hlower)

theorem fScale_three_ten : fScale 3 10 = 10 := fScale_three_small 10 (by decide)

#print axioms fScale_three_small
#print axioms fScale_three_ten

end Erdos650

