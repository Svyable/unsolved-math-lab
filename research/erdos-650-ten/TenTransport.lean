import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Max

set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos650TenTransport

def HasMatching (A : Finset ℕ) (x L : ℝ) (r : ℕ) : Prop :=
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧ (∀ i, x < (b i : ℝ) ∧ (b i : ℝ) < x + L) ∧
    (∀ i, a i ∣ b i)

noncomputable def fScale (c : ℝ) (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (c * (N : ℝ)) r}

private def lastMultiple (k a : ℕ) : ℕ := k - k % a

private lemma lastMultiple_dvd (k a : ℕ) : a ∣ lastMultiple k a := by
  refine ⟨k/a, ?_⟩
  have h := Nat.mod_add_div k a
  unfold lastMultiple
  omega

private lemma lastMultiple_bounds (k a : ℕ) (ha : 0 < a) :
    lastMultiple k a ≤ k ∧ k < lastMultiple k a + a := by
  have h := Nat.mod_lt k ha
  have h' := Nat.mod_le k a
  unfold lastMultiple
  omega

/-- The unique deficient profile, as in #109 TenCore. -/
private theorem unique_deficiency (s m l r : Nat)
    (hs : s ≤ 10) (hd : m+l+r < s)
    (hl : s ≤ m*l) (hr : s ≤ m*r+1) :
    s=10 ∧ m=5 ∧ l=2 ∧ r=2 := by
  have hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨
      m=6 ∨ m=7 ∨ m=8 ∨ m=9 := by omega
  rcases hm with h|h|h|h|h|h|h|h|h|h <;> subst m <;> omega

theorem integer_matching (A : Finset ℕ) (N k : ℕ) (hA : A.card ≤ 10)
    (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    ∃ f : (↑A : Set ℕ) → ℕ, Function.Injective f ∧
      ∀ a, k < f a ∧ f a < k+3*N ∧ a.val ∣ f a := by
  classical
  let t (a : (↑A : Set ℕ)) : Finset ℕ := (Finset.Ioo k (k+3*N)).filter (fun b => a.val ∣ b)
  suffices hm : ∀ s : Finset (↑A : Set ℕ), s.card ≤ (s.biUnion t).card by
    obtain ⟨f, hi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hm
    refine ⟨f, hi, fun a => ?_⟩
    have h := hf a
    simpa [t, and_assoc] using h
  intro s
  let G := s.biUnion t
  let L := G.filter (fun b => b ≤ k+N)
  let M := G.filter (fun b => k+N < b ∧ b ≤ k+2*N)
  let R := G.filter (fun b => k+2*N < b)
  have hLM : Disjoint L M := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [L, M, Finset.mem_filter] at hb hc
    omega
  have hMR : Disjoint (L ∪ M) R := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [Finset.mem_union, L, M, R, Finset.mem_filter] at hb hc
    rcases hb with h | h <;> omega
  have heq : L ∪ M ∪ R = G := by
    ext b
    by_cases hb : b ∈ G
    · (simp [L, M, R, hb]; omega)
    · simp [L, M, R, hb]
  have hG : L.card + M.card + R.card = G.card := by
    rw [← Finset.card_union_of_disjoint hLM, ← Finset.card_union_of_disjoint hMR, heq]
  have hN (a : (↑A : Set ℕ)) : 1 ≤ a.val ∧ a.val ≤ N := ha a.val a.property
  have memG {a : (↑A : Set ℕ)} {b : ℕ} (hs : a ∈ s) (hb : k < b)
      (hb' : b < k+3*N) (hd : a.val ∣ b) : b ∈ G := by
    exact Finset.mem_biUnion.mpr ⟨a, hs, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb,hb'⟩,hd⟩⟩
  let pair (c : ℕ) (a : (↑A : Set ℕ)) : ℕ × ℕ :=
    (lastMultiple c a.val, lastMultiple c a.val + a.val)
  have pairinj (c : ℕ) : Function.Injective (pair c) := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [pair] at h1 h2
    apply Subtype.ext
    omega
  have hpair : ∀ a ∈ s, pair (k+N) a ∈ L ×ˢ M := by
    intro a hsa
    change a ∈ s at hsa
    have ⟨ha0, han⟩ := hN a
    have ⟨hl, hr⟩ := lastMultiple_bounds (k+N) a.val (by omega)
    have hd := lastMultiple_dvd (k+N) a.val
    change pair (k+N) a ∈ L ×ˢ M
    rw [Finset.mem_product]
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega) hd, hl⟩,
      Finset.mem_filter.mpr ⟨memG hsa (by omega) (by omega) (dvd_add hd (dvd_refl _)),
         hr, by omega⟩⟩
  have h₁ : s.card ≤ L.card*M.card := by
    rw [← Finset.card_product]
    exact Finset.card_le_card_of_injOn (pair (k+N)) hpair (pairinj _).injOn
  let s' := s.filter (fun a => a.val < N)
  have hdropped : s.card ≤ s'.card + 1 := by
    by_cases h : ∃ a ∈ s, a.val = N
    · obtain ⟨a, hsa, haN⟩ := h
      have he : s' = s.erase a := by
        ext b
        simp only [s', Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hb, hlt⟩
          refine ⟨fun eq => ?_, hb⟩
          subst b
          omega
        · rintro ⟨hne, hb⟩
          refine ⟨hb, lt_of_le_of_ne (hN b).2 ?_⟩
          intro hval
          exact hne (Subtype.ext (hval.trans haN.symm))
      rw [he, Finset.card_erase_add_one hsa]
    · have he : s' = s := by
        ext b
        simp only [s', Finset.mem_filter]
        exact ⟨And.left, fun hb => ⟨hb,
          lt_of_le_of_ne (hN b).2 (fun eq => h ⟨b,hb,eq⟩)⟩⟩
      rw [he]
      omega
  have h₂ : s'.card ≤ M.card*R.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+2*N)) ?_ (pairinj _).injOn
    intro a hsa
    change a ∈ s' at hsa
    obtain ⟨has, han⟩ := Finset.mem_filter.mp hsa
    have ⟨ha0, _⟩ := hN a
    have ⟨hl, hr⟩ := lastMultiple_bounds (k+2*N) a.val (by omega)
    have hd := lastMultiple_dvd (k+2*N) a.val
    change pair (k+2*N) a ∈ M ×ˢ R
    rw [Finset.mem_product]
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG has (by omega) (by omega) hd, by omega, hl⟩,
      Finset.mem_filter.mpr ⟨memG has (by omega) (by omega) (dvd_add hd (dvd_refl _)), hr⟩⟩
  have hcard : s.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn Subtype.val (fun a _ => a.property) ?_
    exact Subtype.val_injective.injOn
  by_contra! hbad
  change G.card < s.card at hbad
  obtain ⟨hs10,hm5,hl2,hr2⟩ := unique_deficiency s.card M.card L.card R.card
    (hcard.trans hA) (by omega) (by rw [Nat.mul_comm]; exact h₁) (by omega)
  have hg9 : G.card = 9 := by omega
  have hsimage : s.image (pair (k+N)) = L ×ˢ M := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
      exact hpair a ha
    · rw [Finset.card_image_of_injective _ (pairinj _), Finset.card_product,
        hl2, hm5, hs10]
      decide
  have sat (w : ℕ) (hw : w ∈ L) (z : ℕ) (hz : z ∈ M) :
      ∃ a ∈ s, a.val = z-w ∧ a.val ∣ w := by
    have hh : (w,z) ∈ s.image (pair (k+N)) := by
      rw [hsimage]
      exact Finset.mem_product.mpr ⟨hw,hz⟩
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hh
    have e1 := congrArg Prod.fst he
    have e2 := congrArg Prod.snd he
    simp only [pair] at e1 e2
    refine ⟨a,ha,by omega,?_⟩
    rw [← e1]
    exact lastMultiple_dvd _ _
  have lbound {w : ℕ} (hw : w ∈ L) : k < w ∧ w ≤ k+N := by
    obtain ⟨hg,hle⟩ := Finset.mem_filter.mp hw
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hg
    exact ⟨(Finset.mem_Ioo.mp (Finset.mem_filter.mp ha).1).1,hle⟩
  have mbound {z : ℕ} (hz : z ∈ M) : k+N < z ∧ z ≤ k+2*N :=
    (Finset.mem_filter.mp hz).2
  have hleft : ∃ u ∈ L, ∃ v ∈ L, u < v := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp (show 1 < L.card by omega)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a,ha,b,hb,h⟩
    · exact ⟨b,hb,a,ha,h⟩
  obtain ⟨u,hu,v,hv,huv⟩ := hleft
  have huB := lbound hu
  have hvB := lbound hv
  have hdouble (w : ℕ) (hw : w ∈ L) (z : ℕ) (hz : z ∈ M) :
      2*z-w ∈ G := by
    obtain ⟨a,ha,haeq,had⟩ := sat w hw z hz
    have hwB := lbound hw
    have hzB := mbound hz
    have haB := hN a
    have hstrict : 2*z-w < k+3*N := by
      by_contra! hge
      obtain ⟨b,_,hbeq,_⟩ := sat u hu z hz
      have hbB := hN b
      omega
    apply memG ha (by omega) hstrict
    rw [show 2*z-w = w+a.val+a.val by omega]
    exact dvd_add (dvd_add had (dvd_refl _)) (dvd_refl _)
  have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
  let t := M.min' hMne
  let T := M.max' hMne
  have ht : t ∈ M := Finset.min'_mem _ _
  have hT : T ∈ M := Finset.max'_mem _ _
  have htB := mbound ht
  have hTB := mbound hT
  have htmin (z : ℕ) (hz : z ∈ M) : t ≤ z := Finset.min'_le _ _ hz
  have hTmax (z : ℕ) (hz : z ∈ M) : z ≤ T := Finset.le_max' _ _ hz
  let B := M.image (fun z : ℕ => 2*z-v)
  have hB5 : B.card = 5 := by
    unfold B
    rw [Finset.card_image_of_injOn]
    · exact hm5
    · intro a ha b hb he
      have haB := mbound ha
      have hbB := mbound hb
      change 2*a-v = 2*b-v at he
      omega
  have bsub : B ⊆ G := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact hdouble v hv y hy
  let e := 2*T-u
  have heG : e ∈ G := hdouble u hu T hT
  have heB : e ∉ B := by
    intro h
    obtain ⟨y,hy,hyE⟩ := Finset.mem_image.mp h
    have hyT := hTmax y hy
    have hyB := mbound hy
    change 2*y-v = 2*T-u at hyE
    omega
  have hBgt (z : ℕ) (hz : z ∈ B) : t < z := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    have hyB := mbound hy
    have hty := htmin y hy
    omega
  have heT : T < e := by dsimp [e]; omega
  have htT := htmin T hT
  have hte : t ∉ insert e B := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · have := hBgt t h
      omega
  have hve : v ∉ insert t (insert e B) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · rcases Finset.mem_insert.mp h with h | h
      · omega
      · have := hBgt v h
        omega
  have hue : u ∉ insert v (insert t (insert e B)) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · omega
    · rcases Finset.mem_insert.mp h with h | h
      · omega
      · rcases Finset.mem_insert.mp h with h | h
        · omega
        · have := hBgt u h
          omega
  let E := insert u (insert v (insert t (insert e B)))
  have hE9 : E.card = 9 := by
    dsimp [E]
    rw [Finset.card_insert_of_notMem hue, Finset.card_insert_of_notMem hve,
      Finset.card_insert_of_notMem hte, Finset.card_insert_of_notMem heB, hB5]
  have hEG : E = G := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact (Finset.mem_filter.mp hu).1
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (Finset.mem_filter.mp hv).1
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact (Finset.mem_filter.mp ht).1
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact heG
            · exact bsub hz
    · omega
  have hpred (z : ℕ) (hz : z ∈ M) (hzt : t < z) :
      2*t-v ≤ z := by
    have hzG := (Finset.mem_filter.mp hz).1
    rw [← hEG] at hzG
    rcases Finset.mem_insert.mp hzG with h | hzG
    · have := mbound hz
      omega
    · rcases Finset.mem_insert.mp hzG with h | hzG
      · have := mbound hz
        omega
      · rcases Finset.mem_insert.mp hzG with h | hzG
        · omega
        · rcases Finset.mem_insert.mp hzG with h | hzG
          · have := hTmax z hz
            omega
          · obtain ⟨y,hy,hyz⟩ := Finset.mem_image.mp hzG
            have := htmin y hy
            omega
  have hTgt : t < T := by
    by_contra! h
    have hsub : M ⊆ {t} := by
      intro z hz
      have h1 := htmin z hz
      have h2 := hTmax z hz
      exact Finset.mem_singleton.mpr (by omega)
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  have hT2 := hpred T hT hTgt
  have he3 : 3*t-2*v < e := by dsimp [e]; omega
  have heBounds : e < k+3*N := by
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp heG
    exact (Finset.mem_Ioo.mp (Finset.mem_filter.mp ha).1).2
  obtain ⟨a,ha,haeq,had⟩ := sat v hv t ht
  have htriple : 3*t-2*v ∈ G := by
    apply memG ha (by omega) (by omega)
    rw [show 3*t-2*v = v+a.val+a.val+a.val by omega]
    exact dvd_add (dvd_add (dvd_add had (dvd_refl _)) (dvd_refl _)) (dvd_refl _)
  rw [← hEG] at htriple
  rcases Finset.mem_insert.mp htriple with h | htriple
  · omega
  · rcases Finset.mem_insert.mp htriple with h | htriple
    · omega
    · rcases Finset.mem_insert.mp htriple with h | htriple
      · omega
      · rcases Finset.mem_insert.mp htriple with h | htriple
        · omega
        · obtain ⟨y,hy,hyE⟩ := Finset.mem_image.mp htriple
          have hty := htmin y hy
          by_cases hyt : y = t
          · subst y
            omega
          · have := hpred y hy (by omega)
            omega

theorem fScale_three_ten : fScale 3 10 = 10 := by
  have hvalid : ∀ (N : ℕ) (A : Finset ℕ), A.card = 10 →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (3 * (N : ℝ)) 10 := by
    intro N A hA hb x hx
    classical
    let k := ⌊x⌋₊
    obtain ⟨f, hfi, hf⟩ := integer_matching A N k hA.le hb
    let e : Fin 10 ≃ (↑A : Set ℕ) :=
      (Fintype.equivFinOfCardEq (by simpa using hA)).symm
    refine ⟨fun i => (e i).val, f ∘ e, Subtype.val_injective.comp e.injective,
      hfi.comp e.injective, fun i => (e i).property, ?_, fun i => (hf (e i)).2.2⟩
    intro i
    have hzero : 0 ≤ x := by linarith
    have hk : (k : ℝ) ≤ x := Nat.floor_le hzero
    have hlt : x < (k : ℝ)+1 := Nat.lt_floor_add_one x
    obtain ⟨hlo,hhi,_⟩ := hf (e i)
    change x < (f (e i) : ℝ) ∧ (f (e i) : ℝ) < x+3*(N:ℝ)
    constructor
    · have hh : ((k+1 : ℕ) : ℝ) ≤ (f (e i) : ℝ) := by exact_mod_cast hlo
      push_cast at hh
      exact hlt.trans_le hh
    · have hh : (f (e i) : ℝ) < ((k+3*N : ℕ) : ℝ) := by exact_mod_cast hhi
      push_cast at hh
      linarith
  have hupper (r : ℕ) (hr : ∀ (N : ℕ) (A : Finset ℕ), A.card = 10 →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (3 * (N : ℝ)) r) : r ≤ 10 := by
    let A : Finset ℕ := Finset.Icc 1 10
    have hA : A.card = 10 := by decide
    obtain ⟨a,b,hai,hbi,ha,hb,hab⟩ :=
      hr 10 A hA (by intro a ha; exact Finset.mem_Icc.mp ha) 1 (by norm_num)
    have hi : Function.Injective (fun i => (⟨a i, ha i⟩ : (↑A : Set ℕ))) :=
      fun _ _ eq => hai (congrArg Subtype.val eq)
    have hc := Fintype.card_le_of_injective _ hi
    simpa [hA] using hc
  unfold fScale
  apply le_antisymm
  · exact csSup_le ⟨10,hvalid⟩ (fun r hr => hupper r hr)
  · exact le_csSup ⟨10,fun r hr => hupper r hr⟩ hvalid

#print axioms integer_matching
#print axioms fScale_three_ten
end Erdos650TenTransport
