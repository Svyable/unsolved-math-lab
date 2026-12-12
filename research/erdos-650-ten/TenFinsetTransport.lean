import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

/- Independent extension of the same-repository nine-point transport at PR #99,
   pinned 4911121d8841980d9af4215ecae12a4990db9c3b, and the written
   saturation proof in PR #102 / audited core #109. Candidate until exact-head CI. -/
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace Erdos650TenTransport

/- These Good/f3 definitions reproduce the statement at
   Svyable/formal-conjectures PR #39, commit
   493c3e827a32acf1d48e3c0b4da81e5c98a88cff,
   research/erdos-triple/Triple.lean (namespace Erdos650Three).
   The adapter below proves equivalence; no proof status is imported. -/
def Good (m r : ℕ) : Prop :=
  ∀ N : ℕ, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.card = m →
  ∀ x : ℝ, 1 ≤ x →
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧
    (∀ i, (b i : ℝ) ∈ Set.Ioo x (x + 3 * (N : ℝ))) ∧
    (∀ i, a i ∣ b i)

noncomputable def f3 (m : ℕ) : ℕ := sSup {r : ℕ | Good m r}

def HasMatching (A : Finset ℕ) (x L : ℝ) (r : ℕ) : Prop :=
  ∃ a b : Fin r → ℕ, Function.Injective a ∧ Function.Injective b ∧
    (∀ i, a i ∈ A) ∧ (∀ i, x < (b i : ℝ) ∧ (b i : ℝ) < x + L) ∧
    (∀ i, a i ∣ b i)

noncomputable def fScale (c : ℝ) (m : ℕ) : ℕ :=
  sSup {r : ℕ | ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
    (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x → HasMatching A x (c * (N : ℝ)) r}

/-- Certified statement bridge, including the quantifier order and open ends. -/
theorem good_iff (m r : ℕ) :
    Good m r ↔ ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x →
      HasMatching A x (3 * (N : ℝ)) r := by
  constructor
  · intro h N A hm hA x hx
    exact h N A (fun a ha => Finset.mem_Icc.mpr (hA a ha)) hm x hx
  · intro h N A hA hm x hx
    exact h N A hm (fun a ha => Finset.mem_Icc.mp (hA ha)) x hx

theorem f3_eq_fScale_three (m : ℕ) : f3 m = fScale 3 m := by
  unfold f3 fScale
  congr 1
  ext r
  exact good_iff m r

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

/-- Split a nonempty finite ordered set at its minimum. -/
private theorem popMin (T : Finset ℕ) (h : 0 < T.card) :
    ∃ a U, T = insert a U ∧ a ∉ U ∧ U.card + 1 = T.card ∧
      ∀ b ∈ U, a < b := by
  classical
  have hn : T.Nonempty := Finset.card_pos.mp h
  let a := T.min' hn
  let U := T.erase a
  have ha : a ∈ T := Finset.min'_mem T hn
  refine ⟨a,U,?_,?_,?_,?_⟩
  · exact (Finset.insert_erase ha).symm
  · simp [U]
  · exact Finset.card_erase_add_one ha
  · intro b hb
    have hb' := Finset.mem_erase.mp hb
    exact lt_of_le_of_ne (Finset.min'_le T b hb'.2) (Ne.symm hb'.1)

private theorem unique_deficiency (s m l r : ℕ)
    (hs : s ≤ 10) (hd : m+l+r < s)
    (hl : s ≤ m*l) (hr : s ≤ m*r+1) :
    s=10 ∧ m=5 ∧ l=2 ∧ r=2 := by
  have hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨
      m=6 ∨ m=7 ∨ m=8 ∨ m=9 := by omega
  rcases hm with h|h|h|h|h|h|h|h|h|h <;> subst m <;> omega

private theorem integer_matching (A : Finset ℕ) (N k : ℕ) (hA : A.card ≤ 10)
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
  have hPairMem (a : (↑A : Set ℕ)) (hsa : a ∈ s) :
      pair (k+N) a ∈ L ×ˢ M := by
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
    exact Finset.card_le_card_of_injOn (pair (k+N)) hPairMem (pairinj _).injOn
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
  by_contra hbad
  change ¬ s.card ≤ G.card at hbad
  obtain ⟨hs10,hm5,hl2,hr2⟩ :=
    unique_deficiency s.card M.card L.card R.card
      (hcard.trans hA) (by omega) (by simpa [Nat.mul_comm] using h₁) (by omega)
  have hsub : s.image (pair (k+N)) ⊆ L ×ˢ M := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    exact hPairMem a ha
  have hsurj : s.image (pair (k+N)) = L ×ˢ M := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_product,Finset.card_image_of_injective _ (pairinj _),hl2,hm5,hs10]
  have sat (u v : ℕ) (hu : u ∈ L) (hv : v ∈ M) :
      ∃ a ∈ s, u+a.val=v ∧ a.val ∣ u ∧ a.val ∣ v := by
    have hp : (u,v) ∈ s.image (pair (k+N)) := by
      rw [hsurj]
      exact Finset.mem_product.mpr ⟨hu,hv⟩
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hp
    have hleft := congrArg Prod.fst he
    have hright := congrArg Prod.snd he
    change lastMultiple (k+N) a.val = u at hleft
    change lastMultiple (k+N) a.val+a.val = v at hright
    have hd := lastMultiple_dvd (k+N) a.val
    exact ⟨a,ha,by omega,hleft ▸ hd,hright ▸ dvd_add hd (dvd_refl _)⟩
  have gBound (z : ℕ) (hz : z ∈ G) : k < z ∧ z < k+3*N := by
    obtain ⟨a,_,hb⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_Ioo.mp (Finset.mem_filter.mp hb).1
  have lBound (z : ℕ) (hz : z ∈ L) : z ≤ k+N :=
    (Finset.mem_filter.mp hz).2
  have mBound (z : ℕ) (hz : z ∈ M) : k+N < z ∧ z ≤ k+2*N :=
    (Finset.mem_filter.mp hz).2
  have rBound (z : ℕ) (hz : z ∈ R) : k+2*N < z :=
    (Finset.mem_filter.mp hz).2
  obtain ⟨l₁,L1,eL1,_,cL1,oL1⟩ := popMin L (by omega)
  obtain ⟨l₂,L2,eL2,_,cL2,oL2⟩ := popMin L1 (by omega)
  have zL : L2 = ∅ := Finset.card_eq_zero.mp (by omega)
  have memL (z : ℕ) : z ∈ L ↔ z=l₁ ∨ z=l₂ := by
    simp [eL1,eL2,zL]
  have hl₁ : l₁ ∈ L := (memL _).mpr (by omega)
  have hl₂ : l₂ ∈ L := (memL _).mpr (by omega)
  have ordL1 : l₁ < l₂ := oL1 _ (by simp [eL2])
  obtain ⟨m₁,M1,eM1,_,cM1,oM1⟩ := popMin M (by omega)
  obtain ⟨m₂,M2,eM2,_,cM2,oM2⟩ := popMin M1 (by omega)
  obtain ⟨m₃,M3,eM3,_,cM3,oM3⟩ := popMin M2 (by omega)
  obtain ⟨m₄,M4,eM4,_,cM4,oM4⟩ := popMin M3 (by omega)
  obtain ⟨m₅,M5,eM5,_,cM5,oM5⟩ := popMin M4 (by omega)
  have zM : M5 = ∅ := Finset.card_eq_zero.mp (by omega)
  have memM (z : ℕ) : z ∈ M ↔ z=m₁ ∨ z=m₂ ∨ z=m₃ ∨ z=m₄ ∨ z=m₅ := by
    simp [eM1,eM2,eM3,eM4,eM5,zM]
  have hm₁ : m₁ ∈ M := (memM _).mpr (by omega)
  have hm₂ : m₂ ∈ M := (memM _).mpr (by omega)
  have hm₃ : m₃ ∈ M := (memM _).mpr (by omega)
  have hm₄ : m₄ ∈ M := (memM _).mpr (by omega)
  have hm₅ : m₅ ∈ M := (memM _).mpr (by omega)
  have ordM1 : m₁ < m₂ := oM1 _ (by simp [eM2])
  have ordM2 : m₂ < m₃ := oM2 _ (by simp [eM3])
  have ordM3 : m₃ < m₄ := oM3 _ (by simp [eM4])
  have ordM4 : m₄ < m₅ := oM4 _ (by simp [eM5])
  obtain ⟨r₁,R1,eR1,_,cR1,oR1⟩ := popMin R (by omega)
  obtain ⟨r₂,R2,eR2,_,cR2,oR2⟩ := popMin R1 (by omega)
  have zR : R2 = ∅ := Finset.card_eq_zero.mp (by omega)
  have memR (z : ℕ) : z ∈ R ↔ z=r₁ ∨ z=r₂ := by
    simp [eR1,eR2,zR]
  have hr₁ : r₁ ∈ R := (memR _).mpr (by omega)
  have hr₂ : r₂ ∈ R := (memR _).mpr (by omega)
  have ordR1 : r₁ < r₂ := oR1 _ (by simp [eR2])
  have ordLM : l₂ < m₁ := by
    have := lBound _ hl₂
    have := (mBound _ hm₁).1
    omega
  have ordMR : m₅ < r₁ := by
    have := (mBound _ hm₅).2
    have := rBound _ hr₁
    omega
  have next (u v : ℕ) (hu : u ∈ L) (hv : v ∈ M) : 2*v-u ∈ G := by
    obtain ⟨a,has,he,_,hd⟩ := sat u v hu hv
    have hb := hN a
    have huv := mBound v hv
    have hlow := lBound u hu
    have hstrict : v+a.val < k+3*N := by
      by_contra! h
      have htop : v = k+2*N := by omega
      have huend : u = k+N := by omega
      have hl := lBound _ hl₂
      obtain ⟨a',_,he',_,_⟩ := sat l₁ v hl₁ hv
      have hb' := hN a'
      omega
    have hm : v+a.val ∈ G := memG has (by omega) hstrict (dvd_add hd (dvd_refl _))
    rw [show 2*v-u=v+a.val by omega]
    exact hm
  have memAll (z : ℕ) (hz : z ∈ G) :
      z=l₁ ∨ z=l₂ ∨ z=m₁ ∨ z=m₂ ∨ z=m₃ ∨ z=m₄ ∨ z=m₅ ∨ z=r₁ ∨ z=r₂ := by
    have h : z ∈ L ∪ M ∪ R := by rw [heq]; exact hz
    simp only [Finset.mem_union,memL,memM,memR] at h
    omega
  have top : r₁ = 2*m₅-l₂ := by
    have h := memAll _ (next l₂ m₅ hl₂ hm₅)
    have h' := memAll _ (next l₁ m₅ hl₁ hm₅)
    omega
  have e₄ : 2*m₄-l₂=m₅ := by
    have h := memAll _ (next l₂ m₄ hl₂ hm₄)
    omega
  have e₃ : 2*m₃-l₂=m₄ := by
    have h := memAll _ (next l₂ m₃ hl₂ hm₃)
    omega
  have e₂ : 2*m₂-l₂=m₃ := by
    have h := memAll _ (next l₂ m₂ hl₂ hm₂)
    omega
  have e₁ : 2*m₁-l₂=m₂ := by
    have h := memAll _ (next l₂ m₁ hl₂ hm₁)
    omega
  obtain ⟨d,hds,hd,_,hdm⟩ := sat l₂ m₁ hl₂ hm₁
  have hdb := hN d
  have hmid : m₂ < m₁+2*d.val ∧ m₁+2*d.val < m₃ := by omega
  have hm₃G : m₃ ∈ G := (Finset.mem_filter.mp hm₃).1
  have hb₃ := gBound _ hm₃G
  have hm₁b := mBound _ hm₁
  have hdiv : d.val ∣ m₁+2*d.val :=
    dvd_add hdm (dvd_mul_left d.val 2)
  have hg3 := memG hds (show k < m₁+2*d.val by omega)
    (show m₁+2*d.val < k+3*N by omega) hdiv
  have h := memAll _ hg3
  omega

/-- Integer marks in the smaller floor window remain strictly inside the
original real window. Both inequalities are strict even when x is integral. -/
theorem floor_open_window {N b : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hlo : ⌊x⌋₊ < b) (hhi : b < ⌊x⌋₊ + 3*N) :
    x < (b : ℝ) ∧ (b : ℝ) < x+3*(N : ℝ) := by
  have hk : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
  have hlt : x < (⌊x⌋₊ : ℝ)+1 := Nat.lt_floor_add_one x
  constructor
  · have hh : ((⌊x⌋₊+1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hlo
    push_cast at hh
    exact hlt.trans_le hh
  · have hh : (b : ℝ) < ((⌊x⌋₊+3*N : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at hh
    linarith

/-- Full matching for every set of at most ten divisors, at the original
N and real offset x. The empty set and the endpoint divisor a = N are included. -/
theorem matching_le_ten (N : ℕ) (A : Finset ℕ) (hA : A.card ≤ 10)
    (hb : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (x : ℝ) (hx : 1 ≤ x) :
    HasMatching A x (3 * (N : ℝ)) A.card := by
  classical
  obtain ⟨f,hfi,hf⟩ := integer_matching A N ⌊x⌋₊ hA hb
  let e : Fin A.card ≃ (↑A : Set ℕ) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => (e i).val, f ∘ e, Subtype.val_injective.comp e.injective,
    hfi.comp e.injective, fun i => (e i).property, ?_, fun i => (hf (e i)).2.2⟩
  intro i
  exact floor_open_window (by linarith : 0 ≤ x) (hf (e i)).1 (hf (e i)).2.1

/-- All exact small values of the three-length variant, including m = 0. -/
theorem fScale_three_eq_of_le_ten (m : ℕ) (hm : m ≤ 10) : fScale 3 m = m := by
  have hvalid : ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x →
      HasMatching A x (3 * (N : ℝ)) m := by
    intro N A hA hb x hx
    simpa only [hA] using matching_le_ten N A (hA.le.trans hm) hb x hx
  have hupper (r : ℕ) (hr : ∀ (N : ℕ) (A : Finset ℕ), A.card = m →
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ N) → ∀ x : ℝ, 1 ≤ x →
      HasMatching A x (3 * (N : ℝ)) r) : r ≤ m := by
    let A : Finset ℕ := Finset.Icc 1 m
    have hA : A.card = m := by simp [A]
    obtain ⟨a,b,hai,hbi,ha,hb,hab⟩ :=
      hr m A hA (by intro a ha; exact Finset.mem_Icc.mp ha) 1 (by norm_num)
    have hi : Function.Injective (fun i => (⟨a i,ha i⟩ : (↑A : Set ℕ))) :=
      fun _ _ eq => hai (congrArg Subtype.val eq)
    have hc := Fintype.card_le_of_injective _ hi
    simpa [hA] using hc
  unfold fScale
  apply le_antisymm
  · exact csSup_le ⟨m,hvalid⟩ (fun r hr => hupper r hr)
  · exact le_csSup ⟨m,fun r hr => hupper r hr⟩ hvalid

theorem fScale_three_ten : fScale 3 10 = 10 :=
  fScale_three_eq_of_le_ten 10 (by decide)

/-- Explicit empty-cardinality boundary of the extremal definition. -/
theorem fScale_three_zero : fScale 3 0 = 0 :=
  fScale_three_eq_of_le_ten 0 (by decide)

theorem f3_eq_of_le_ten (m : ℕ) (hm : m ≤ 10) : f3 m = m := by
  rw [f3_eq_fScale_three, fScale_three_eq_of_le_ten m hm]

theorem f3_ten : f3 10 = 10 := f3_eq_of_le_ten 10 (by decide)

#print axioms good_iff
#print axioms f3_eq_fScale_three
#print axioms f3_eq_of_le_ten
#print axioms f3_ten
#print axioms floor_open_window
#print axioms matching_le_ten
#print axioms fScale_three_eq_of_le_ten
#print axioms fScale_three_ten
#print axioms fScale_three_zero
end Erdos650TenTransport
