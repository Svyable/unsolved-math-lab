import FourHall
import ClosedTriple

/-!
The next four-block case uses genuine consecutive-multiple closure.
The first/second cuts and final open boundary are kept on the same N,k,S.
This is a candidate until its exact-commit build and transitive dependency audit pass.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

namespace Erdos650.WeightedMulticut

def fourNeighbors (N k a : ℕ) : Finset ℕ :=
  (Finset.Ioo k (k+4*N)).filter (fun b => a ∣ b)

private def prev (cut a : ℕ) : ℕ := cut - cut % a

private theorem prev_dvd (cut a : ℕ) : a ∣ prev cut a := by
  refine ⟨cut/a,?_⟩
  have h := Nat.mod_add_div cut a
  unfold prev
  omega

private theorem prev_bounds (cut a : ℕ) (ha : 0 < a) :
    prev cut a ≤ cut ∧ cut < prev cut a+a := by
  have h := Nat.mod_lt cut ha
  have h' := Nat.mod_le cut a
  unfold prev
  omega

/-- All Hall subsets through nineteen in the actual four-block window. -/
theorem hall_nineteen (S : Finset ℕ) (N k : ℕ)
    (hs : S.card ≤ 19) (hS : ∀ a ∈ S, 1 ≤ a ∧ a ≤ N) :
    S.card ≤ (S.biUnion (fourNeighbors N k)).card := by
  classical
  let G := S.biUnion (fourNeighbors N k)
  have memG {a b : ℕ} (ha : a ∈ S) (hb : k < b) (hb' : b < k+4*N)
      (hd : a ∣ b) : b ∈ G := by
    exact Finset.mem_biUnion.mpr ⟨a,ha,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hb,hb'⟩,hd⟩⟩
  by_cases hs18 : S.card ≤ 18
  · obtain ⟨f,hi,hf⟩ := integer_matching_four S N k hs18 hS
    let g : (↑S : Set ℕ) → (↑G : Set ℕ) := fun a =>
      ⟨f a,memG a.property (hf a).1 (hf a).2.1 (hf a).2.2⟩
    have hg : Function.Injective g := by
      intro a b h
      exact hi (congrArg Subtype.val h)
    have hc := Fintype.card_le_of_injective g hg
    simpa [G] using hc
  have hs19 : S.card = 19 := by omega
  have hN : 0 < N := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have := hS a ha
    omega
  let L := G.filter (fun b => b ≤ k+N)
  let M := G.filter (fun b => k+N < b ∧ b ≤ k+2*N)
  let R := G.filter (fun b => k+2*N < b ∧ b ≤ k+3*N)
  let V := G.filter (fun b => k+3*N < b)
  have hLM : Disjoint L M := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [L,M,Finset.mem_filter] at hb hc
    omega
  have hLMR : Disjoint (L ∪ M) R := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [Finset.mem_union,L,M,R,Finset.mem_filter] at hb hc
    rcases hb with h|h <;> omega
  have hLMRV : Disjoint (L ∪ M ∪ R) V := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hc
    simp only [Finset.mem_union,L,M,R,V,Finset.mem_filter] at hb hc
    rcases hb with (h|h)|h <;> omega
  have heq : L ∪ M ∪ R ∪ V = G := by
    ext b
    by_cases hb : b ∈ G
    · (simp [L,M,R,V,hb]; omega)
    · simp [L,M,R,V,hb]
  have hGcard : L.card+M.card+R.card+V.card = G.card := by
    rw [← Finset.card_union_of_disjoint hLM,← Finset.card_union_of_disjoint hLMR,
      ← Finset.card_union_of_disjoint hLMRV,heq]
  let pair (cut a : ℕ) : ℕ × ℕ := (prev cut a,prev cut a+a)
  have pairinj (cut : ℕ) : Function.Injective (pair cut) := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [pair] at h₁ h₂
    omega
  have cap₁ : S.card ≤ L.card*M.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+N)) ?_ (pairinj _).injOn
    intro a ha
    have ⟨ha0,haN⟩ := hS a ha
    have ⟨hl,hr⟩ := prev_bounds (k+N) a (by omega)
    have hd := prev_dvd (k+N) a
    apply Finset.mem_product.mpr
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG ha (by omega) (by omega) hd,hl⟩,
      Finset.mem_filter.mpr ⟨memG ha (by omega) (by omega) (dvd_add hd (dvd_refl _)),
        hr,by omega⟩⟩
  have cap₂ : S.card ≤ M.card*R.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+2*N)) ?_ (pairinj _).injOn
    intro a ha
    have ⟨ha0,haN⟩ := hS a ha
    have ⟨hl,hr⟩ := prev_bounds (k+2*N) a (by omega)
    have hd := prev_dvd (k+2*N) a
    apply Finset.mem_product.mpr
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG ha (by omega) (by omega) hd,by omega,hl⟩,
      Finset.mem_filter.mpr ⟨memG ha (by omega) (by omega) (dvd_add hd (dvd_refl _)),
        hr,by omega⟩⟩
  let T := S.filter (fun a => a < N)
  have Tcard : S.card ≤ T.card+1 := by
    have hU : (S.filter (fun a => ¬ a < N)).card ≤ 1 := by
      have hsub : S.filter (fun a => ¬ a < N) ⊆ ({N} : Finset ℕ) := by
        intro a ha
        obtain ⟨haS,haN⟩ := Finset.mem_filter.mp ha
        have := (hS a haS).2
        simp only [Finset.mem_singleton]
        omega
      simpa using Finset.card_le_card hsub
    have hsplit := Finset.card_filter_add_card_filter_not (s := S) (p := fun a => a < N)
    dsimp [T]
    omega
  have cap₃ : T.card ≤ R.card*V.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (pair (k+3*N)) ?_ (pairinj _).injOn
    intro a ha
    obtain ⟨haS,haN⟩ := Finset.mem_filter.mp ha
    have ha0 := (hS a haS).1
    have ⟨hl,hr⟩ := prev_bounds (k+3*N) a (by omega)
    have hd := prev_dvd (k+3*N) a
    apply Finset.mem_product.mpr
    dsimp only [pair]
    exact ⟨Finset.mem_filter.mpr ⟨memG haS (by omega) (by omega) hd,by omega,hl⟩,
      Finset.mem_filter.mpr ⟨memG haS (by omega) (by omega) (dvd_add hd (dvd_refl _)),hr⟩⟩
  change S.card ≤ G.card
  by_contra! hbad
  have hg18 : L.card+M.card+R.card+V.card ≤ 18 := by omega
  have hcap₁ : 19 ≤ L.card*M.card := by omega
  have hcap₂ : 19 ≤ M.card*R.card := by omega
  have hcap₃ : 18 ≤ R.card*V.card := by omega
  by_cases hex : N ∈ S ∧ N ∣ k
  · have hb₁ : k+N ∈ G :=
      memG hex.1 (by omega) (by omega) (dvd_add hex.2 (dvd_refl N))
    have hb₂ : k+2*N ∈ G :=
      memG hex.1 (by omega) (by omega) (dvd_add hex.2 (dvd_mul_left N 2))
    let L' := G.filter (fun b => b < k+N)
    let M' := G.filter (fun b => k+N ≤ b ∧ b < k+2*N)
    have hLeq : insert (k+N) L' = L := by
      ext b
      simp only [L',L,Finset.mem_insert,Finset.mem_filter]
      constructor
      · rintro (rfl|h)
        · exact ⟨hb₁,by omega⟩
        · exact ⟨h.1,by omega⟩
      · intro h
        by_cases he : b=k+N
        · exact Or.inl he
        · exact Or.inr ⟨h.1,by omega⟩
    have hLnot : k+N ∉ L' := by simp [L']
    have hLcard : L'.card+1=L.card := by
      rw [← hLeq,Finset.card_insert_of_notMem hLnot]
    have hMeq : insert (k+2*N) M' = insert (k+N) M := by
      ext b
      simp only [M',M,Finset.mem_insert,Finset.mem_filter]
      constructor
      · rintro (rfl|h)
        · exact Or.inr ⟨hb₂,by omega,by omega⟩
        · by_cases he : b=k+N
          · exact Or.inl he
          · exact Or.inr ⟨h.1,by omega,by omega⟩
      · rintro (rfl|h)
        · exact Or.inr ⟨hb₁,by omega,by omega⟩
        · by_cases he : b=k+2*N
          · exact Or.inl he
          · exact Or.inr ⟨h.1,by omega,by omega⟩
    have hMnot : k+2*N ∉ M' := by simp [M']
    have hMnot' : k+N ∉ M := by simp [M]
    have hMcard : M'.card=M.card := by
      have hc := congrArg Finset.card hMeq
      rw [Finset.card_insert_of_notMem hMnot,
        Finset.card_insert_of_notMem hMnot'] at hc
      omega
    have shifted : T.card ≤ L'.card*M'.card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (pair (k+N-1)) ?_ (pairinj _).injOn
      intro a ha
      obtain ⟨haS,haN⟩ := Finset.mem_filter.mp ha
      have ha0 := (hS a haS).1
      have ⟨hl,hr⟩ := prev_bounds (k+N-1) a (by omega)
      have hd := prev_dvd (k+N-1) a
      apply Finset.mem_product.mpr
      dsimp only [pair]
      exact ⟨Finset.mem_filter.mpr ⟨memG haS (by omega) (by omega) hd,by omega⟩,
        Finset.mem_filter.mpr ⟨memG haS (by omega) (by omega) (dvd_add hd (dvd_refl _)),
          by omega,by omega⟩⟩
    have hLcard' : L'.card=L.card-1 := by omega
    rw [hLcard',hMcard] at shifted
    exact Erdos650ClosedTriple.nineteen_shifted_impossible
      L.card M.card R.card V.card hcap₁ hcap₂ hcap₃ hg18 (by omega)
  · have full₃ : S.card ≤ R.card*V.card := by
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (pair (k+3*N)) ?_ (pairinj _).injOn
      intro a ha
      have ⟨ha0,haN⟩ := hS a ha
      have ⟨hl,hr⟩ := prev_bounds (k+3*N) a (by omega)
      have hd := prev_dvd (k+3*N) a
      have htop : prev (k+3*N) a+a < k+4*N := by
        by_cases hae : a=N
        · have hknot : ¬ N ∣ k := by
            intro hk
            apply hex
            exact ⟨hae ▸ ha,hk⟩
          have hne : prev (k+3*N) a ≠ k+3*N := by
            intro he
            have hdiv : N ∣ k+3*N := by
              rw [he] at hd
              simpa only [hae] using hd
            have hkmod : k % N = 0 := by
              simpa [Nat.add_mod,Nat.mul_mod] using Nat.mod_eq_zero_of_dvd hdiv
            exact hknot (Nat.dvd_of_mod_eq_zero hkmod)
          omega
        · omega
      apply Finset.mem_product.mpr
      dsimp only [pair]
      exact ⟨Finset.mem_filter.mpr ⟨memG ha (by omega) (by omega) hd,by omega,hl⟩,
        Finset.mem_filter.mpr ⟨memG ha (by omega) htop (dvd_add hd (dvd_refl _)),hr⟩⟩
    obtain ⟨i,j,c,hij,hc,hcover,hleft,hright,hcorners⟩ :=
      Erdos650ClosedTriple.closed_triple_inventory S G N k hS (by
        intro a ha b hb hb' hd
        exact memG ha hb (by omega) hd)
    have full₃' : 19 ≤ R.card*V.card := by omega
    exact Erdos650ClosedTriple.nineteen_closed_impossible
      L.card M.card R.card V.card hcap₁ hcap₂ full₃' hg18
      i j c (by simpa [M] using hij) (by simpa [L,R] using hc)
      (by simpa [hs19,L,R] using hcover) (by simpa [hs19,L] using hleft)
      (by simpa [hs19,R] using hright) (by simpa [L,M,R] using hcorners)

/-- Integer matching through nineteen; Hall is applied to the actual multiples. -/
theorem integer_matching_four_nineteen (A : Finset ℕ) (N k : ℕ)
    (hA : A.card ≤ 19) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) :
    ∃ f : (↑A : Set ℕ) → ℕ, Function.Injective f ∧
      ∀ a, k < f a ∧ f a < k+4*N ∧ a.val ∣ f a := by
  classical
  let t (a : (↑A : Set ℕ)) := fourNeighbors N k a.val
  suffices hm : ∀ s : Finset (↑A : Set ℕ), s.card ≤ (s.biUnion t).card by
    obtain ⟨f,hi,hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hm
    refine ⟨f,hi,fun a => ?_⟩
    have h := hf a
    simpa [t,fourNeighbors,and_assoc] using h
  intro s
  let S := s.image Subtype.val
  have hScard : S.card=s.card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  have hsA : S ⊆ A := by
    intro a haS
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp haS
    exact b.property
  have hs19 : S.card ≤ 19 := (Finset.card_le_card hsA).trans hA
  have hall := hall_nineteen S N k hs19 (fun a haS => ha a (hsA haS))
  have hU : S.biUnion (fourNeighbors N k) = s.biUnion t := by
    ext b
    simp only [S,Finset.mem_biUnion,Finset.mem_image,t]
    constructor
    · rintro ⟨a,⟨a',ha',rfl⟩,hb⟩
      exact ⟨a',ha',hb⟩
    · rintro ⟨a,ha',hb⟩
      exact ⟨a.val,⟨a,ha',rfl⟩,hb⟩
  rwa [hScard,hU] at hall

/-- Full real-window result: nineteen arbitrary strides at most N can all be matched. -/
theorem full_matching_four_nineteen (A : Finset ℕ) (N : ℕ) (x : ℝ)
    (hA : A.card ≤ 19) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (hx : 1 ≤ x) :
    ∃ f : (↑A : Set ℕ) → ℕ, Function.Injective f ∧
      ∀ a, x < (f a : ℝ) ∧ (f a : ℝ) < x+4*(N : ℝ) ∧ a.val ∣ f a := by
  classical
  let k := ⌊x⌋₊
  obtain ⟨f,hi,hf⟩ := integer_matching_four_nineteen A N k hA ha
  refine ⟨f,hi,?_⟩
  intro a
  have hk : (k : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < (k : ℝ)+1 := Nat.lt_floor_add_one x
  obtain ⟨hlo,hhi,hd⟩ := hf a
  refine ⟨?_,?_,hd⟩
  · have hh : ((k+1 : ℕ) : ℝ) ≤ (f a : ℝ) := by exact_mod_cast hlo
    push_cast at hh
    exact hlt.trans_le hh
  · have hh : (f a : ℝ) < ((k+4*N : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at hh
    linarith

theorem hasMatching_four_nineteen (m N : ℕ) (A : Finset ℕ) (hm : m ≤ 19)
    (hA : A.card=m) (ha : ∀ a ∈ A, 1 ≤ a ∧ a ≤ N) (x : ℝ) (hx : 1 ≤ x) :
    HasMatching A x (4*(N : ℝ)) m := by
  classical
  obtain ⟨f,hi,hf⟩ := full_matching_four_nineteen A N x (by omega) ha hx
  let e : Fin m ≃ (↑A : Set ℕ) :=
    (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  refine ⟨fun i => (e i).val,f ∘ e,Subtype.val_injective.comp e.injective,
    hi.comp e.injective,fun i => (e i).property,?_,fun i => (hf (e i)).2.2⟩
  intro i
  exact ⟨(hf (e i)).1,(hf (e i)).2.1⟩

theorem fScale_four_of_le_nineteen (m : ℕ) (hm : m ≤ 19) : fScale 4 m=m := by
  have hvalid : ∀ (N : ℕ) (A : Finset ℕ), A.card=m →
      (∀ a ∈ A,1≤a ∧ a≤N) → ∀ x : ℝ,1≤x → HasMatching A x (4*(N:ℝ)) m := by
    intro N A hA ha x hx
    exact hasMatching_four_nineteen m N A hm hA ha x hx
  have hupper (r : ℕ) (hr : ∀ (N : ℕ) (A : Finset ℕ), A.card=m →
      (∀ a ∈ A,1≤a ∧ a≤N) → ∀ x : ℝ,1≤x → HasMatching A x (4*(N:ℝ)) r) : r≤m := by
    let A : Finset ℕ := Finset.Icc 1 m
    have hA : A.card=m := by simp [A]
    obtain ⟨a,_,hai,_,ha,_,_⟩ :=
      hr m A hA (by intro a ha; exact Finset.mem_Icc.mp ha) 1 (by norm_num)
    have hi : Function.Injective (fun i => (⟨a i,ha i⟩ : (↑A:Set ℕ))) :=
      fun _ _ eq => hai (congrArg Subtype.val eq)
    have hc := Fintype.card_le_of_injective _ hi
    simpa [hA] using hc
  unfold fScale
  apply le_antisymm
  · exact csSup_le ⟨m,hvalid⟩ (fun r hr => hupper r hr)
  · exact le_csSup ⟨m,fun r hr => hupper r hr⟩ hvalid

theorem fScale_four_nineteen : fScale 4 19=19 :=
  fScale_four_of_le_nineteen 19 (by decide)

end Erdos650.WeightedMulticut

#print axioms Erdos650.WeightedMulticut.hall_nineteen
#print axioms Erdos650.WeightedMulticut.integer_matching_four_nineteen
#print axioms Erdos650.WeightedMulticut.full_matching_four_nineteen
#print axioms Erdos650.WeightedMulticut.hasMatching_four_nineteen
#print axioms Erdos650.WeightedMulticut.fScale_four_of_le_nineteen
#print axioms Erdos650.WeightedMulticut.fScale_four_nineteen
