/- Boundary charging for the actual open-window neighbor graph.
   Equality forces a collapse on the far half of the middle band.
   The full thirteen-point Hall theorem is not asserted. -/
import Lean
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat


set_option warningAsError true
set_option maxHeartbeats 2000000

namespace Erdos650BoundaryDefect

open Finset

/-- A boundary cell is either missing itself or charges a distinct missing
cell off that boundary. All charges remain in the same finite rectangle. -/
theorem boundary_column_defect_exact (L M : Finset ℕ) (E : Finset (ℕ × ℕ))
    (c u₀ : ℕ) (f : ℕ → ℕ) (hE : E ⊆ L ×ˢ M) (hc : c ∈ M)
    (hu₀ : u₀ ∈ L) (hi : Set.InjOn f (L : Set ℕ))
    (hf : ∀ u ∈ L, (u,c) ∈ E → f u ∈ M ∧ f u ≠ c ∧ (u₀,f u) ∉ E) :
    E.card + L.card ≤ L.card * M.card ∧
    (E.card + L.card = L.card * M.card →
      ∀ u ∈ L, ∀ v ∈ M, v ≠ c → (u,v) ∉ E →
        u = u₀ ∧ ∃ t ∈ L, f t = v) := by
  classical
  let g (u : ℕ) : ℕ × ℕ := if (u,c) ∈ E then (u₀,f u) else (u,c)
  have maps : ∀ u ∈ L, g u ∈ (L ×ˢ M) \ E := by
    intro u hu
    by_cases h : (u,c) ∈ E
    · have hh := hf u hu h
      exact mem_sdiff.mpr ⟨by simp only [g,h,if_true]; exact mem_product.mpr ⟨hu₀,hh.1⟩,
        by simpa [g,h] using hh.2.2⟩
    · exact mem_sdiff.mpr ⟨by simp only [g,h,if_false]; exact mem_product.mpr ⟨hu,hc⟩,
        by simp [g,h]⟩
  have inj : Set.InjOn g (L : Set ℕ) := by
    intro u hu v hv eq
    by_cases h : (u,c) ∈ E <;> by_cases h' : (v,c) ∈ E
    · have ef : f u = f v := by simpa [g,h,h'] using congrArg Prod.snd eq
      exact hi hu hv ef
    · have ef : f u = c := by simpa [g,h,h'] using congrArg Prod.snd eq
      exact False.elim ((hf u hu h).2.1 ef)
    · have ef : f v = c := by simpa [g,h,h'] using (congrArg Prod.snd eq).symm
      exact False.elim ((hf v hv h').2.1 ef)
    · simpa [g,h,h'] using congrArg Prod.fst eq
  have hh := card_le_card_of_injOn g maps inj
  rw [card_sdiff_of_subset hE, card_product] at hh
  have hsize : E.card ≤ L.card * M.card := by
    simpa only [card_product] using card_le_card hE
  refine ⟨by omega, ?_⟩
  intro sat u hu v hv hv' hnot
  have sub : L.image g ⊆ (L ×ˢ M) \ E := by
    intro p hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact maps t ht
  have allholes := eq_of_subset_of_card_le sub (by
    rw [card_sdiff_of_subset hE,card_product,card_image_of_injOn inj]; omega)
  have hole : (u,v) ∈ (L ×ˢ M) \ E :=
    mem_sdiff.mpr ⟨mem_product.mpr ⟨hu,hv⟩,hnot⟩
  rw [← allholes] at hole
  obtain ⟨t,ht,heq⟩ := mem_image.mp hole
  by_cases he : (t,c) ∈ E
  · simp only [g,he,if_true,Prod.mk.injEq] at heq
    exact ⟨heq.1.symm,t,ht,heq.2⟩
  · simp only [g,he,if_false,Prod.mk.injEq] at heq
    exact False.elim (hv' heq.2.symm)

theorem boundary_column_defect (L M : Finset ℕ) (E : Finset (ℕ × ℕ))
    (c u₀ : ℕ) (f : ℕ → ℕ) (hE : E ⊆ L ×ˢ M) (hc : c ∈ M)
    (hu₀ : u₀ ∈ L) (hi : Set.InjOn f (L : Set ℕ))
    (hf : ∀ u ∈ L, (u,c) ∈ E → f u ∈ M ∧ f u ≠ c ∧ (u₀,f u) ∉ E) :
    E.card + L.card ≤ L.card * M.card :=
  (boundary_column_defect_exact L M E c u₀ f hE hc hu₀ hi hf).1

/-- The transposed charging statement. -/
theorem boundary_row_defect_exact (M R : Finset ℕ) (E : Finset (ℕ × ℕ))
    (c z₀ : ℕ) (f : ℕ → ℕ) (hE : E ⊆ M ×ˢ R) (hc : c ∈ M)
    (hz₀ : z₀ ∈ R) (hi : Set.InjOn f (R : Set ℕ))
    (hf : ∀ z ∈ R, (c,z) ∈ E → f z ∈ M ∧ f z ≠ c ∧ (f z,z₀) ∉ E) :
    E.card + R.card ≤ M.card * R.card ∧
    (E.card + R.card = M.card * R.card →
      ∀ z ∈ R, ∀ v ∈ M, v ≠ c → (v,z) ∉ E →
        z = z₀ ∧ ∃ t ∈ R, f t = v) := by
  classical
  let E' := E.image Prod.swap
  have hm (x y : ℕ) : (x,y) ∈ E' ↔ (y,x) ∈ E := by
    constructor
    · intro h
      obtain ⟨p,hp,eq⟩ := mem_image.mp h
      have hswap := congrArg Prod.swap eq
      have hp' : p = (y,x) := by simpa using hswap
      simpa [hp'] using hp
    · intro h
      exact mem_image.mpr ⟨(y,x),h,rfl⟩
  have he : E' ⊆ R ×ˢ M := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have h := mem_product.mp (hE hq)
    exact mem_product.mpr ⟨h.2,h.1⟩
  have hsize : E'.card = E.card := card_image_of_injective E (by
    intro p q eq
    have h := congrArg Prod.swap eq
    simpa using h)
  have forced (z : ℕ) (hz : z ∈ R) (h : (z,c) ∈ E') :
      f z ∈ M ∧ f z ≠ c ∧ (z₀,f z) ∉ E' := by
    have hh := hf z hz ((hm z c).mp h)
    exact ⟨hh.1,hh.2.1,fun hh' => hh.2.2 ((hm z₀ (f z)).mp hh')⟩
  have h := boundary_column_defect_exact R M E' c z₀ f he hc hz₀ hi forced
  rw [hsize,Nat.mul_comm R.card] at h
  refine ⟨h.1, ?_⟩
  intro sat z hz v hv hv' hnot
  exact h.2 sat z hz v hv hv' (fun hh => hnot ((hm z v).mp hh))


theorem boundary_row_defect (M R : Finset ℕ) (E : Finset (ℕ × ℕ))
    (c z₀ : ℕ) (f : ℕ → ℕ) (hE : E ⊆ M ×ˢ R) (hc : c ∈ M)
    (hz₀ : z₀ ∈ R) (hi : Set.InjOn f (R : Set ℕ))
    (hf : ∀ z ∈ R, (c,z) ∈ E → f z ∈ M ∧ f z ≠ c ∧ (f z,z₀) ∉ E) :
    E.card + R.card ≤ M.card * R.card :=
  (boundary_row_defect_exact M R E c z₀ f hE hc hz₀ hi hf).1

/-- At capacity every off-boundary hole sits on a single outer line.
Its reflected witness forbids that witness's entire far row. Two distinct
far points then leave no holes, and two full reflected images cannot fit. -/
theorem far_half_collapse (U V W : Finset ℕ) (root c : ℕ)
    (edge : ℕ → ℕ → Prop) (hu : U.Nonempty) (hw : W.card ≤ U.card)
    (holes : ∀ u ∈ U, ∀ v ∈ V, ¬edge u v → u=root ∧ ∃ t ∈ U, t+v=2*c)
    (forbid : ∀ t ∈ U, ∀ x ∈ V, ∀ y ∈ V, t+x=2*c → ¬edge t y)
    (step : ∀ u ∈ U, ∀ v ∈ V, edge u v → ∃ z ∈ W, u+z=2*v) :
    V.card ≤ 1 := by
  classical
  rw [card_le_one]
  intro x hx y hy
  by_contra hne
  have full (u : ℕ) (hu' : u ∈ U) (v : ℕ) (hv : v ∈ V) : edge u v := by
    by_contra hn
    obtain ⟨_,t,ht,he⟩ := holes u hu' v hv hn
    have refl (w : ℕ) (hw' : w ∈ V) : root+w=2*c := by
      obtain ⟨_,r,hr,her⟩ := holes t ht w hw' (forbid t ht v hv w hw' he)
      have hroot := (holes r hr w hw' (forbid r hr w hw' w hw' her)).1
      omega
    have h₁ := refl x hx
    have h₂ := refl y hy
    omega
  have total (v : ℕ) (hv : v ∈ V) : U.image (fun u => 2*v-u) = W := by
    have inW (u : ℕ) (h : u ∈ U) : 2*v-u ∈ W ∧ u ≤ 2*v := by
      obtain ⟨z,hz,he⟩ := step u h v hv (full u h v hv)
      rw [show 2*v-u=z by omega]
      exact ⟨hz, by omega⟩
    have inj : Set.InjOn (fun u => 2*v-u) (U : Set ℕ) := by
      intro a ha b hb eq
      have h₁ := (inW a ha).2
      have h₂ := (inW b hb).2
      dsimp only at eq
      omega
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨u,h,rfl⟩ := mem_image.mp hz
      exact (inW u h).1
    · rwa [card_image_of_injOn inj]
  let a := U.min' hu
  have ha : a ∈ U := min'_mem U hu
  have cmp (v : ℕ) (hv : v ∈ V) (w : ℕ) (hw' : w ∈ V) : v ≤ w := by
    obtain ⟨z,hz,he⟩ := step a ha v hv (full a ha v hv)
    rw [← total w hw'] at hz
    obtain ⟨b,hb,hbz⟩ := mem_image.mp hz
    have hab : a ≤ b := min'_le U b hb
    have hwb := step b hb w hw' (full b hb w hw')
    obtain ⟨_,_,hwb⟩ := hwb
    omega
  exact hne (Nat.le_antisymm (cmp x hx y hy) (cmp y hy x hx))

noncomputable def neighbors (A : Finset ℕ) (k N : ℕ) : Finset ℕ := by
  classical
  exact (Ioo k (k+3*N)).filter (fun b => ∃ a ∈ A, a ∣ b)

def lastMultiple (k a : ℕ) : ℕ := k-k%a

private theorem last_dvd (k a : ℕ) : a ∣ lastMultiple k a := by
  refine ⟨k/a, ?_⟩
  have h := Nat.mod_add_div k a
  unfold lastMultiple
  omega

private theorem last_bounds (k a : ℕ) (ha : 0<a) :
    lastMultiple k a ≤ k ∧ k < lastMultiple k a+a := by
  have h := Nat.mod_lt k ha
  have h' := Nat.mod_le k a
  unfold lastMultiple
  omega

private theorem mem_neighbors {A : Finset ℕ} {k N a b : ℕ}
    (ha : a ∈ A) (hlo : k<b) (hhi : b<k+3*N) (hd : a ∣ b) :
    b ∈ neighbors A k N := by
  classical
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hlo,hhi⟩,⟨a,ha,hd⟩⟩

private theorem neighbor_bounds {A : Finset ℕ} {k N b : ℕ}
    (h : b ∈ neighbors A k N) : k<b ∧ b<k+3*N := by
  classical
  exact mem_Ioo.mp (mem_filter.mp h).1

/-- The actual shifted first-cut image loses an entire column in capacity.
Only membership of the first cut is required; alignment later supplies it. -/
theorem first_cut_defect_exact (A : Finset ℕ) (k N : ℕ) (hN : 0<N)
    (hA : ∀ a ∈ A, 0<a ∧ a≤N) (hcut : k+N ∈ neighbors A k N) :
    let G := neighbors A k N
    let L := G.filter (fun b => b<k+N)
    let M := G.filter (fun b => k+N≤b ∧ b<k+2*N)
    (A.erase N).card + L.card ≤ L.card*M.card ∧
    ((A.erase N).card + L.card = L.card*M.card → L.Nonempty →
      (G.filter (fun z => k+2*N < z)).card ≤ L.card →
      (M.filter (fun v => 2*k+3*N ≤ 2*v)).card ≤ 1) := by
  classical
  dsimp only
  let G := neighbors A k N
  let L := G.filter (fun b => b<k+N)
  let M := G.filter (fun b => k+N≤b ∧ b<k+2*N)
  let T := A.erase N
  let pair (a : ℕ) := (lastMultiple (k+N-1) a,lastMultiple (k+N-1) a+a)
  let E := T.image pair
  have ha {a : ℕ} (h : a∈T) : 0<a ∧ a<N := by
    have hh := mem_erase.mp h
    have hb := hA a hh.2
    omega
  have pi : Set.InjOn pair (T : Set ℕ) := by
    intro a _ b _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp [pair] at h₁ h₂
    omega
  have size : E.card = T.card := card_image_of_injOn pi
  have hp {a : ℕ} (ht : a∈T) : pair a ∈ L ×ˢ M := by
    have hb := last_bounds (k+N-1) a (ha ht).1
    have hc := ha ht
    have hd := last_dvd (k+N-1) a
    have hm := (mem_erase.mp ht).2
    dsimp only [pair]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_neighbors hm (by omega) (by omega) hd,by omega⟩,
      mem_filter.mpr ⟨mem_neighbors hm (by omega) (by omega) (Nat.dvd_add hd (dvd_refl _)),
        by omega,by omega⟩⟩
  have he : E ⊆ L ×ˢ M := by
    intro p hp'
    obtain ⟨a,ht,rfl⟩ := mem_image.mp hp'
    exact hp ht
  by_cases hn : L.Nonempty
  · let u₀ := L.min' hn
    have hu₀ : u₀∈L := min'_mem L hn
    have minimum (a : ℕ) (ht : a∈T) : u₀≤k+a := by
      have hc := ha ht
      have hb := last_bounds k a hc.1
      have hd := Nat.dvd_add (last_dvd k a) (dvd_refl a)
      have hm : lastMultiple k a+a∈L := mem_filter.mpr
        ⟨mem_neighbors (mem_erase.mp ht).2 (by omega) (by omega) hd,by omega⟩
      have hh := min'_le L _ hm
      dsimp only [u₀]
      omega
    have hc : k+N∈M := mem_filter.mpr ⟨hcut,by omega,by omega⟩
    have reflinj : Set.InjOn (fun u => 2*(k+N)-u) (L : Set ℕ) := by
      intro u hu v hv eq
      have h₁ := (mem_filter.mp hu).2
      have h₂ := (mem_filter.mp hv).2
      dsimp only at eq
      omega
    have forced (u : ℕ) (hu : u∈L) (hpair : (u,k+N)∈E) :
        2*(k+N)-u∈M ∧ 2*(k+N)-u≠k+N ∧ (u₀,2*(k+N)-u)∉E := by
      obtain ⟨a,ht,heq⟩ := mem_image.mp hpair
      have hu' : lastMultiple (k+N-1) a=u := congrArg Prod.fst heq
      have hv' : lastMultiple (k+N-1) a+a=k+N := congrArg Prod.snd heq
      have hab := ha ht
      have hl := (mem_filter.mp hu).2
      have hv : 2*(k+N)-u=k+N+a := by omega
      have hd : a∣k+N := by
        rw [← hv']
        exact Nat.dvd_add (last_dvd _ _) (dvd_refl _)
      refine ⟨?_,by omega,?_⟩
      · rw [hv]
        exact mem_filter.mpr ⟨mem_neighbors (mem_erase.mp ht).2 (by omega) (by omega)
          (Nat.dvd_add hd (dvd_refl _)),by omega,by omega⟩
      · intro hbad
        obtain ⟨b,hb,eq⟩ := mem_image.mp hbad
        have h₁ : lastMultiple (k+N-1) b=u₀ := congrArg Prod.fst eq
        have h₂ : lastMultiple (k+N-1) b+b=2*(k+N)-u := congrArg Prod.snd eq
        have hsmall := ha hb
        have hmin := minimum a ht
        omega
    have charge := boundary_column_defect_exact L M E (k+N) u₀ _ he hc hu₀ reflinj forced
    rw [size] at charge
    refine ⟨charge.1, ?_⟩
    intro sat _ hw
    let V := M.filter (fun v => 2*k+3*N ≤ 2*v)
    have hole := charge.2 sat
    apply far_half_collapse L V _ u₀ (k+N) (fun u v => (u,v) ∈ E) hn hw
    · intro u hu v hv hnot
      obtain ⟨hvm,hvhi⟩ := mem_filter.mp hv
      obtain ⟨hr,t,ht,htv⟩ := hole u hu v hvm (by omega) hnot
      have ht' := (mem_filter.mp ht).2
      exact ⟨hr,t,ht,by omega⟩
    · intro t _ x hx y hy heq hxy
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      obtain ⟨a,ht,ee⟩ := mem_image.mp hxy
      have hab := ha ht
      simp only [pair,Prod.mk.injEq] at ee
      omega
    · intro u hu v hv huv
      have hu' := (mem_filter.mp hu).2
      have hv' := (mem_filter.mp hv).2
      have hvb := (mem_filter.mp (mem_filter.mp hv).1).2
      obtain ⟨a,ht,heq⟩ := mem_image.mp huv
      have hab := ha ht
      simp only [pair,Prod.mk.injEq] at heq
      have hd : a ∣ v := by
        rw [← heq.2]
        exact Nat.dvd_add (last_dvd _ _) (dvd_refl _)
      refine ⟨v+a,mem_filter.mpr ⟨?_,by omega⟩,by omega⟩
      exact mem_neighbors (mem_erase.mp ht).2 (by omega) (by omega)
        (Nat.dvd_add hd (dvd_refl _))
  · have hz : L.card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    have hh := card_le_card he
    rw [card_product,hz,zero_mul,size] at hh
    refine ⟨?_, fun _ h => False.elim (hn h)⟩
    change T.card+L.card≤L.card*M.card
    omega


theorem first_cut_defect (A : Finset ℕ) (k N : ℕ) (hN : 0<N)
    (hA : ∀ a ∈ A, 0<a ∧ a≤N) (hcut : k+N ∈ neighbors A k N) :
    let G := neighbors A k N
    let L := G.filter (fun b => b<k+N)
    let M := G.filter (fun b => k+N≤b ∧ b<k+2*N)
    (A.erase N).card + L.card ≤ L.card*M.card :=
  (first_cut_defect_exact A k N hN hA hcut).1

/-- The actual second-cut image loses an entire row in capacity. -/
theorem second_cut_defect_exact (A : Finset ℕ) (k N : ℕ) (hN : 0<N)
    (hA : ∀ a ∈ A, 0<a ∧ a≤N) (hcut : k+2*N ∈ neighbors A k N) :
    let G := neighbors A k N
    let M := G.filter (fun b => k+N<b ∧ b≤k+2*N)
    let R := G.filter (fun b => k+2*N<b)
    (A.erase N).card + R.card ≤ M.card*R.card ∧
    ((A.erase N).card + R.card = M.card*R.card → R.Nonempty →
      (G.filter (fun u => u < k+N)).card ≤ R.card →
      (M.filter (fun v => 2*v ≤ 2*k+3*N)).card ≤ 1) := by
  classical
  dsimp only
  let G := neighbors A k N
  let M := G.filter (fun b => k+N<b ∧ b≤k+2*N)
  let R := G.filter (fun b => k+2*N<b)
  let T := A.erase N
  let pair (a : ℕ) := (lastMultiple (k+2*N) a,lastMultiple (k+2*N) a+a)
  let E := T.image pair
  have ha {a : ℕ} (h : a∈T) : 0<a ∧ a<N := by
    have hh := mem_erase.mp h
    have hb := hA a hh.2
    omega
  have pi : Set.InjOn pair (T : Set ℕ) := by
    intro a _ b _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp [pair] at h₁ h₂
    omega
  have size : E.card = T.card := card_image_of_injOn pi
  have hp {a : ℕ} (ht : a∈T) : pair a ∈ M ×ˢ R := by
    have hb := last_bounds (k+2*N) a (ha ht).1
    have hc := ha ht
    have hd := last_dvd (k+2*N) a
    have hm := (mem_erase.mp ht).2
    dsimp only [pair]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_neighbors hm (by omega) (by omega) hd,
      by omega,by omega⟩, mem_filter.mpr ⟨mem_neighbors hm (by omega) (by omega)
        (Nat.dvd_add hd (dvd_refl _)),by omega⟩⟩
  have he : E ⊆ M ×ˢ R := by
    intro p hp'
    obtain ⟨a,ht,rfl⟩ := mem_image.mp hp'
    exact hp ht
  by_cases hn : R.Nonempty
  · let z₀ := R.max' hn
    have hz₀ : z₀∈R := max'_mem R hn
    have maximum (a : ℕ) (ht : a∈T) : k+3*N≤z₀+a := by
      have hc := ha ht
      have hb := last_bounds (k+3*N-1) a hc.1
      have hd := last_dvd (k+3*N-1) a
      have hm : lastMultiple (k+3*N-1) a∈R := mem_filter.mpr
        ⟨mem_neighbors (mem_erase.mp ht).2 (by omega) (by omega) hd,by omega⟩
      have hh := le_max' R _ hm
      dsimp only [z₀]
      omega
    have hc : k+2*N∈M := mem_filter.mpr ⟨hcut,by omega,by omega⟩
    have reflinj : Set.InjOn (fun z => 2*(k+2*N)-z) (R : Set ℕ) := by
      intro z hz w hw eq
      have h₁ := neighbor_bounds (mem_filter.mp hz).1
      have h₂ := neighbor_bounds (mem_filter.mp hw).1
      dsimp only at eq
      omega
    have forced (z : ℕ) (hz : z∈R) (hpair : (k+2*N,z)∈E) :
        2*(k+2*N)-z∈M ∧ 2*(k+2*N)-z≠k+2*N ∧ (2*(k+2*N)-z,z₀)∉E := by
      obtain ⟨a,ht,heq⟩ := mem_image.mp hpair
      have hu' : lastMultiple (k+2*N) a=k+2*N := congrArg Prod.fst heq
      have hv' : lastMultiple (k+2*N) a+a=z := congrArg Prod.snd heq
      have hab := ha ht
      have hw : 2*(k+2*N)-z=k+2*N-a := by omega
      have hd : a∣k+2*N := by rw [← hu']; exact last_dvd _ _
      refine ⟨?_,by omega,?_⟩
      · rw [hw]
        exact mem_filter.mpr ⟨mem_neighbors (mem_erase.mp ht).2 (by omega) (by omega)
          (Nat.dvd_sub hd (dvd_refl _)),by omega,by omega⟩
      · intro hbad
        obtain ⟨b,hb,eq⟩ := mem_image.mp hbad
        have h₁ : lastMultiple (k+2*N) b=2*(k+2*N)-z := congrArg Prod.fst eq
        have h₂ : lastMultiple (k+2*N) b+b=z₀ := congrArg Prod.snd eq
        have hsmall := ha hb
        have hmax := maximum a ht
        omega
    have charge := boundary_row_defect_exact M R E (k+2*N) z₀ _ he hc hz₀ reflinj forced
    rw [size] at charge
    refine ⟨charge.1, ?_⟩
    intro sat _ hw
    let V := M.filter (fun v => 2*v ≤ 2*k+3*N)
    have hole := charge.2 sat
    apply far_half_collapse R V _ z₀ (k+2*N) (fun z v => (v,z) ∈ E) hn hw
    · intro z hz v hv hnot
      obtain ⟨hvm,hvlo⟩ := mem_filter.mp hv
      obtain ⟨hr,t,ht,htv⟩ := hole z hz v hvm (by omega) hnot
      have ht' := neighbor_bounds (mem_filter.mp ht).1
      exact ⟨hr,t,ht,by omega⟩
    · intro t _ x hx y hy heq hxy
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      obtain ⟨a,ht,ee⟩ := mem_image.mp hxy
      have hab := ha ht
      simp only [pair,Prod.mk.injEq] at ee
      omega
    · intro z hz v hv hvz
      have hz' := (mem_filter.mp hz).2
      have hv' := (mem_filter.mp hv).2
      have hvb := (mem_filter.mp (mem_filter.mp hv).1).2
      obtain ⟨a,ht,heq⟩ := mem_image.mp hvz
      have hab := ha ht
      simp only [pair,Prod.mk.injEq] at heq
      have hd : a ∣ v := by
        rw [← heq.1]
        exact last_dvd _ _
      refine ⟨v-a,mem_filter.mpr ⟨?_,by omega⟩,by omega⟩
      exact mem_neighbors (mem_erase.mp ht).2 (by omega) (by omega)
        (Nat.dvd_sub hd (dvd_refl _))
  · have hz : R.card=0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)
    have hh := card_le_card he
    rw [card_product,hz,Nat.mul_zero,size] at hh
    refine ⟨?_, fun _ h => False.elim (hn h)⟩
    change T.card+R.card≤M.card*R.card
    omega


theorem second_cut_defect (A : Finset ℕ) (k N : ℕ) (hN : 0<N)
    (hA : ∀ a ∈ A, 0<a ∧ a≤N) (hcut : k+2*N ∈ neighbors A k N) :
    let G := neighbors A k N
    let M := G.filter (fun b => k+N<b ∧ b≤k+2*N)
    let R := G.filter (fun b => k+2*N<b)
    (A.erase N).card + R.card ≤ M.card*R.card :=
  (second_cut_defect_exact A k N hN hA hcut).1

/-- Both actual boundary charges, assuming only membership of the cut points. -/
theorem cut_capacities (A : Finset ℕ) (k N : ℕ) (hN : 0<N)
    (hA : ∀ a ∈ A, 0<a ∧ a≤N)
    (hcut₁ : k+N∈neighbors A k N) (hcut₂ : k+2*N∈neighbors A k N) :
    let G := neighbors A k N
    let L := G.filter (fun b => b<k+N)
    let M := G.filter (fun b => k+N<b ∧ b≤k+2*N)
    let R := G.filter (fun b => k+2*N<b)
    (A.erase N).card≤L.card*(M.card-1) ∧ (A.erase N).card≤(M.card-1)*R.card := by
  classical
  dsimp only
  let G := neighbors A k N
  let L := G.filter (fun b => b<k+N)
  let ML := G.filter (fun b => k+N≤b ∧ b<k+2*N)
  let M := G.filter (fun b => k+N<b ∧ b≤k+2*N)
  let R := G.filter (fun b => k+2*N<b)
  have hcut₂M : k+2*N∈M := mem_filter.mpr ⟨hcut₂,by omega,by omega⟩
  have he : ML = insert (k+N) (M.erase (k+2*N)) := by
    ext b
    simp only [ML,M,mem_filter,mem_insert,mem_erase]
    constructor
    · rintro ⟨hg,hlo,hhi⟩
      by_cases h : b=k+N
      · exact Or.inl h
      · exact Or.inr ⟨by omega,hg,by omega,by omega⟩
    · rintro (h | ⟨hne,hg,hlo,hhi⟩)
      · subst b
        exact ⟨hcut₁,by omega,by omega⟩
      · exact ⟨hg,by omega,by omega⟩
  have hn : k+N∉M.erase (k+2*N) := by
    intro h
    have hh := (mem_filter.mp (mem_erase.mp h).2).2
    omega
  have hsize : ML.card=M.card := by
    rw [he,card_insert_of_notMem hn,card_erase_of_mem hcut₂M]
    have hp := card_pos.mpr ⟨k+2*N,hcut₂M⟩
    omega
  have hfirst := first_cut_defect A k N hN hA hcut₁
  have hsecond := second_cut_defect A k N hN hA hcut₂
  change (A.erase N).card+L.card≤L.card*ML.card at hfirst
  change (A.erase N).card+R.card≤M.card*R.card at hsecond
  rw [hsize] at hfirst
  change (A.erase N).card≤L.card*(M.card-1) ∧ (A.erase N).card≤(M.card-1)*R.card
  constructor
  · rw [Nat.mul_sub,Nat.mul_one]
    omega
  · rw [Nat.sub_mul,Nat.one_mul]
    omega

/-- Alignment supplies both actual cut points. -/
theorem aligned_capacities (A : Finset ℕ) (k N : ℕ) (hN : 0<N)
    (hA : ∀ a ∈ A, 0<a ∧ a≤N) (hmem : N∈A) (hk : N∣k) :
    let G := neighbors A k N
    let L := G.filter (fun b => b<k+N)
    let M := G.filter (fun b => k+N<b ∧ b≤k+2*N)
    let R := G.filter (fun b => k+2*N<b)
    A.card-1≤L.card*(M.card-1) ∧ A.card-1≤(M.card-1)*R.card := by
  have hcut₁ : k+N∈neighbors A k N := mem_neighbors hmem (by omega) (by omega)
    (Nat.dvd_add hk (dvd_refl _))
  have hd₂ : N∣2*N := ⟨2,by omega⟩
  have hcut₂ : k+2*N∈neighbors A k N := mem_neighbors hmem (by omega) (by omega)
    (Nat.dvd_add hk hd₂)
  have h := cut_capacities A k N hN hA hcut₁ hcut₂
  simpa only [card_erase_of_mem hmem] using h

/-- The exact neighbor partition retains the known first cut as its own point. -/
theorem neighbor_partition (G : Finset ℕ) (k N : ℕ) (hcut : k+N∈G) :
    let L := G.filter (fun b => b<k+N)
    let M := G.filter (fun b => k+N<b ∧ b≤k+2*N)
    let R := G.filter (fun b => k+2*N<b)
    G.card=L.card+M.card+R.card+1 := by
  classical
  dsimp only
  let L := G.filter (fun b => b<k+N)
  let M := G.filter (fun b => k+N<b ∧ b≤k+2*N)
  let R := G.filter (fun b => k+2*N<b)
  have hd₁ : Disjoint L M := by
    refine disjoint_left.mpr ?_
    intro b hb hc
    have h₁ := (mem_filter.mp hb).2
    have h₂ := (mem_filter.mp hc).2
    omega
  have hd₂ : Disjoint (L ∪ M) R := by
    refine disjoint_left.mpr ?_
    intro b hb hc
    have hh := (mem_filter.mp hc).2
    rcases mem_union.mp hb with h|h
    · have h' := (mem_filter.mp h).2
      omega
    · have h' := (mem_filter.mp h).2
      omega
  have hn : k+N∉L ∪ M ∪ R := by
    simp only [L,M,R,mem_union,mem_filter]
    omega
  have he : insert (k+N) (L ∪ M ∪ R)=G := by
    ext b
    by_cases hb : b∈G
    · (simp [L,M,R,hb]; omega)
    · have hne : b≠k+N := by intro eq; subst b; exact hb hcut
      simp [L,M,R,hb,hne]
  change G.card=L.card+M.card+R.card+1
  rw [← he,card_insert_of_notMem hn,card_union_of_disjoint hd₂,
    card_union_of_disjoint hd₁]

/-- The strengthened capacities leave only two deficient aligned profiles
through thirteen. Here l is the strict left-interior count. -/
theorem aligned_thirteen_profile (s l m r : ℕ) (hs₀ : 0<s) (hm₀ : 0<m)
    (hs : s≤13) (hd : l+m+r+1<s)
    (hl : s-1≤l*(m-1)) (hr : s-1≤(m-1)*r) :
    s=13 ∧ ((l=2 ∧ m=7 ∧ r=2) ∨ (l=3 ∧ m=5 ∧ r=3)) := by
  have hm : m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨
      m=7 ∨ m=8 ∨ m=9 ∨ m=10 ∨ m=11 ∨ m=12 := by omega
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h <;> subst m <;> omega

/-- Actual aligned deficient neighborhoods through thirteen have one of
exactly two cardinality profiles. This is an actual-graph reduction. -/
theorem aligned_deficient_thirteen (A : Finset ℕ) (k N : ℕ) (hN : 0<N)
    (hA : ∀ a ∈ A, 0<a ∧ a≤N) (hmem : N∈A) (hk : N∣k)
    (hs : A.card≤13) (hbad : (neighbors A k N).card<A.card) :
    let G := neighbors A k N
    let L := G.filter (fun b => b<k+N)
    let M := G.filter (fun b => k+N<b ∧ b≤k+2*N)
    let R := G.filter (fun b => k+2*N<b)
    A.card=13 ∧ ((L.card=2 ∧ M.card=7 ∧ R.card=2) ∨
      (L.card=3 ∧ M.card=5 ∧ R.card=3)) := by
  classical
  dsimp only
  let G := neighbors A k N
  let L := G.filter (fun b => b<k+N)
  let M := G.filter (fun b => k+N<b ∧ b≤k+2*N)
  let R := G.filter (fun b => k+2*N<b)
  have hcut₁ : k+N∈G := mem_neighbors hmem (by omega) (by omega)
    (Nat.dvd_add hk (dvd_refl _))
  have hd₂ : N∣2*N := ⟨2,by omega⟩
  have hcut₂ : k+2*N∈G := mem_neighbors hmem (by omega) (by omega) (Nat.dvd_add hk hd₂)
  have hm : 0<M.card := card_pos.mpr ⟨k+2*N,mem_filter.mpr ⟨hcut₂,by omega,by omega⟩⟩
  have hs₀ : 0<A.card := card_pos.mpr ⟨N,hmem⟩
  have hpartition : G.card=L.card+M.card+R.card+1 := neighbor_partition G k N hcut₁
  have hcaps := aligned_capacities A k N hN hA hmem hk
  change A.card-1≤L.card*(M.card-1) ∧ A.card-1≤(M.card-1)*R.card at hcaps
  exact aligned_thirteen_profile A.card L.card M.card R.card hs₀ hm hs
    (by change G.card<A.card at hbad; omega) hcaps.1 hcaps.2

/-- Without the removed maximum stride the same two capacities exclude
every deficient profile through thirteen. -/
theorem thirteen_no_boundary_profile (s l m r : ℕ)
    (hs : s≤13) (hd : l+m+r+1<s)
    (hl : s≤l*(m-1)) (hr : s≤(m-1)*r) : False := by
  have hm : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨
      m=7 ∨ m=8 ∨ m=9 ∨ m=10 ∨ m=11 ∨ m=12 := by omega
  rcases hm with h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst m <;> omega

/-- A genuine thirteen-point neighborhood bound under explicit cut
membership, with the ambient maximum absent from the stride set. -/
theorem neighborhood_card_thirteen_of_two_cuts (A : Finset ℕ) (k N : ℕ) (hN : 0<N)
    (hA : ∀ a ∈ A, 0<a ∧ a≤N) (hnot : N∉A) (hs : A.card≤13)
    (hcut₁ : k+N∈neighbors A k N) (hcut₂ : k+2*N∈neighbors A k N) :
    A.card≤(neighbors A k N).card := by
  classical
  let G := neighbors A k N
  let L := G.filter (fun b => b<k+N)
  let M := G.filter (fun b => k+N<b ∧ b≤k+2*N)
  let R := G.filter (fun b => k+2*N<b)
  have hT : A.erase N=A := by
    ext a
    simp only [mem_erase]
    constructor
    · exact And.right
    · intro ha
      exact ⟨fun eq => hnot (eq ▸ ha),ha⟩
  have hpartition : G.card=L.card+M.card+R.card+1 := neighbor_partition G k N hcut₁
  have hcaps := cut_capacities A k N hN hA hcut₁ hcut₂
  change (A.erase N).card≤L.card*(M.card-1) ∧
    (A.erase N).card≤(M.card-1)*R.card at hcaps
  rw [hT] at hcaps
  by_contra hbad
  have hlt : G.card<A.card := Nat.lt_of_not_ge hbad
  exact thirteen_no_boundary_profile A.card L.card M.card R.card hs
    (by omega) hcaps.1 hcaps.2

/-- A single-middle row with its midpoint in the lower half cannot use the
left boundary as its left coordinate. -/
theorem low_midpoint_capacity (S L R : Finset ℕ) (k N : ℕ)
    (u v z : ℕ → ℕ) (hcut : k+N∈L)
    (hu : ∀ a∈S, u a∈L) (hz : ∀ a∈S, z a∈R)
    (hr : ∀ y∈R, k+2*N<y)
    (he : ∀ a∈S, u a+z a=2*v a)
    (hv : ∀ a∈S, 2*v a≤2*k+3*N)
    (hi : Set.InjOn (fun a => (u a,z a)) (S : Set ℕ)) :
    S.card≤(L.card-1)*R.card := by
  classical
  rw [← card_erase_of_mem hcut,← card_product]
  refine card_le_card_of_injOn (fun a => (u a,z a)) ?_ hi
  intro a ha
  refine mem_product.mpr ⟨mem_erase.mpr ⟨?_,hu a ha⟩,hz a ha⟩
  have h₁ := he a ha
  have h₂ := hv a ha
  have h₃ := hr _ (hz a ha)
  dsimp only
  omega

/-- The (standard l,m,r)=(3,7,2) branch fails once the same lower-half
inventory accounts for the known left boundary. Actual half-cut transport
is kept separate from this scalar implication. -/
theorem aligned_three_seven_two_impossible (i j c : ℕ)
    (hsplit : i+j=7) (hc : c≤6)
    (hdouble : 24≤3*i+2*j+c)
    (hlow : 12≤2*(j+2)) : False := by
  omega

/-- Every actual neighborhood with both cuts occupied has enough marks
through thirteen, even when the maximum stride is present and unaligned. -/
theorem two_cut_thirteen (A : Finset ℕ) (k N : ℕ) (hN : 0<N)
    (hA : ∀ a ∈ A, 0<a ∧ a≤N) (hs : A.card≤13)
    (hx : k+N∈neighbors A k N) (hy : k+2*N∈neighbors A k N) :
    A.card ≤ (neighbors A k N).card := by
  classical
  by_cases hm : N ∈ A
  · let G := neighbors A k N
    let L := G.filter (fun b => b<k+N)
    let B := G.filter (fun b => k+N≤b ∧ b<k+2*N)
    let M := G.filter (fun b => k+N<b ∧ b≤k+2*N)
    let R := G.filter (fun b => k+2*N<b)
    have hpart : G.card=L.card+M.card+R.card+1 := neighbor_partition G k N hx
    have hyM : k+2*N ∈ M := mem_filter.mpr ⟨hy,by omega,by omega⟩
    have hmx : 0<M.card := card_pos.mpr ⟨_,hyM⟩
    have hs₀ : 0<A.card := card_pos.mpr ⟨N,hm⟩
    have caps := cut_capacities A k N hN hA hx hy
    change (A.erase N).card≤L.card*(M.card-1) ∧ (A.erase N).card≤(M.card-1)*R.card at caps
    have hdel := card_erase_of_mem hm
    rw [hdel] at caps
    by_contra hbad
    have hd : G.card < A.card := Nat.lt_of_not_ge hbad
    obtain ⟨hs13,hprofile⟩ := aligned_thirteen_profile A.card L.card M.card R.card
      hs₀ hmx hs (by omega) caps.1 caps.2
    have sz : B.card = M.card := by
      have he : B = insert (k+N) (M.erase (k+2*N)) := by
        ext b
        simp only [B,M,mem_filter,mem_insert,mem_erase]
        by_cases hb : b=k+N
        · subst b; change k+N ∈ G at hx; simp [hx]; omega
        · constructor
          · rintro ⟨hg,hlo,hhi⟩
            exact Or.inr ⟨by omega,hg,by omega,by omega⟩
          · rintro (heq | ⟨hne,hg,hlo,hhi⟩)
            · exact False.elim (hb heq)
            · exact ⟨hg,by omega,by omega⟩
      have hn : k+N ∉ M.erase (k+2*N) := by
        intro h
        have := (mem_filter.mp (mem_erase.mp h).2).2
        omega
      rw [he,card_insert_of_notMem hn,card_erase_of_mem hyM]; omega
    have satL : (A.erase N).card + L.card = L.card * B.card := by
      rw [sz,hdel,hs13]
      rcases hprofile with ⟨hl,hm',_⟩|⟨hl,hm',_⟩ <;> rw [hl,hm']
    have satR : (A.erase N).card + R.card = M.card * R.card := by
      rw [hdel,hs13]
      rcases hprofile with ⟨_,hm',hr⟩|⟨_,hm',hr⟩ <;> rw [hm',hr]
    have hi : (B.filter (fun v => 2*k+3*N ≤ 2*v)).card ≤ 1 :=
      (first_cut_defect_exact A k N hN hA hx).2 satL
        (show L.Nonempty from card_pos.mp (by omega)) (show R.card ≤ L.card by omega)
    have lo : (M.filter (fun v => 2*v ≤ 2*k+3*N)).card ≤ 1 :=
      (second_cut_defect_exact A k N hN hA hy).2 satR
        (show R.Nonempty from card_pos.mp (by omega)) (show L.card ≤ R.card by omega)
    have cover : M.erase (k+2*N) ⊆
        (B.filter (fun v => 2*k+3*N ≤ 2*v)) ∪ (M.filter (fun v => 2*v ≤ 2*k+3*N)) := by
      intro v hv
      obtain ⟨hne,hmv⟩ := mem_erase.mp hv
      obtain ⟨hg,h₁,h₂⟩ := mem_filter.mp hmv
      by_cases h : 2*v ≤ 2*k+3*N
      · exact mem_union_right _ (mem_filter.mpr ⟨hmv,h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hg,by omega,by omega⟩,by omega⟩)
    have hh := (card_le_card cover).trans (card_union_le _ _)
    rw [card_erase_of_mem hyM] at hh
    omega
  · exact neighborhood_card_thirteen_of_two_cuts A k N hN hA hm hs hx hy

theorem aligned_thirteen (A : Finset ℕ) (k N : ℕ) (hN : 0<N)
    (hA : ∀ a ∈ A, 0<a ∧ a≤N) (hs : A.card≤13) (hm : N∈A) (hk : N∣k) :
    A.card ≤ (neighbors A k N).card := by
  apply two_cut_thirteen A k N hN hA hs
  · exact mem_neighbors hm (by omega) (by omega) (Nat.dvd_add hk (dvd_refl _))
  · exact mem_neighbors hm (by omega) (by omega) (Nat.dvd_add hk (show N∣2*N from ⟨2,by omega⟩))

#print axioms boundary_column_defect_exact
#print axioms boundary_row_defect_exact
#print axioms far_half_collapse
#print axioms first_cut_defect_exact
#print axioms second_cut_defect_exact
#print axioms two_cut_thirteen
#print axioms aligned_thirteen

#print axioms boundary_column_defect
#print axioms boundary_row_defect
#print axioms first_cut_defect
#print axioms second_cut_defect
#print axioms cut_capacities
#print axioms aligned_capacities
#print axioms neighbor_partition
#print axioms aligned_thirteen_profile
#print axioms aligned_deficient_thirteen
#print axioms thirteen_no_boundary_profile
#print axioms neighborhood_card_thirteen_of_two_cuts
#print axioms low_midpoint_capacity
#print axioms aligned_three_seven_two_impossible

end Erdos650BoundaryDefect
