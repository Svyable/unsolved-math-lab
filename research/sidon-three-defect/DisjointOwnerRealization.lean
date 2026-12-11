namespace SidonDisjointOwners

def DiffUnique (A : Int → Prop) : Prop :=
  ∀ x y u v : Int, A x → A y → A u → A v →
    x < y → u < v → y - x = v - u → x = u ∧ y = v

def GapFree (A : Int → Prop) (d : Int) : Prop :=
  ∀ x y : Int, A x → A y → y - x ≠ d

def Bounded (A : Int → Prop) (H : Int) : Prop :=
  ∀ x : Int, A x → 0 ≤ x ∧ x ≤ H

def plant (A : Int → Prop) (p d : Int) (x : Int) : Prop :=
  A x ∨ x = p ∨ x = p + d

theorem ordered_plant {A : Int → Prop} {H p d x y : Int}
    (hb : Bounded A H) (hp : H < p) (hd : 0 < d)
    (hx : plant A p d x) (hy : plant A p d y) (hlt : x < y) :
    (A x ∧ A y) ∨ (A x ∧ y = p) ∨
      (A x ∧ y = p + d) ∨ (x = p ∧ y = p + d) := by
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr (Or.inl ⟨hx, hy⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
  · have := hb y hy
    omega
  · omega
  · exact Or.inr (Or.inr (Or.inr ⟨hx, hy⟩))
  · have := hb y hy
    omega
  · omega
  · omega

/-- Adding a pair far to the right preserves uniqueness of differences
if its gap is absent from the old set. -/
theorem plant_unique {A : Int → Prop} {H p d : Int}
    (_hH : 0 ≤ H) (hb : Bounded A H) (hs : DiffUnique A)
    (hd : 0 < d) (hdH : d ≤ H) (hp : 2 * H < p)
    (hf : GapFree A d) : DiffUnique (plant A p d) := by
  intro x y u v hx hy hu hv hxy huv he
  rcases ordered_plant hb (by omega) hd hx hy hxy with h1 | h1 | h1 | h1 <;>
    rcases ordered_plant hb (by omega) hd hu hv huv with h2 | h2 | h2 | h2
  · exact hs x y u v h1.1 h1.2 h2.1 h2.2 hxy huv he
  · have := hb x h1.1; have := hb y h1.2; have := hb u h2.1
    omega
  · have := hb x h1.1; have := hb y h1.2; have := hb u h2.1
    omega
  · exact False.elim (hf x y h1.1 h1.2 (by omega))
  · have := hb x h1.1; have := hb u h2.1; have := hb v h2.2
    omega
  · omega
  · exact False.elim (hf x u h1.1 h2.1 (by omega))
  · have := hb x h1.1
    omega
  · have := hb x h1.1; have := hb u h2.1; have := hb v h2.2
    omega
  · exact False.elim (hf u x h2.1 h1.1 (by omega))
  · omega
  · have := hb x h1.1
    omega
  · exact False.elim (hf u v h2.1 h2.2 (by omega))
  · have := hb u h2.1
    omega
  · have := hb u h2.1
    omega
  · omega

/-- Planting one short gap creates no other short gaps. -/
theorem plant_no_other_short_gap {A : Int → Prop} {H p d t : Int}
    (hH : 0 ≤ H) (hb : Bounded A H) (hd : 0 < d)
    (hp : 2 * H < p) (ht : 0 < t) (htH : t ≤ H)
    (hne : t ≠ d) (hf : GapFree A t) : GapFree (plant A p d) t := by
  intro x y hx hy he
  have hxy : x < y := by omega
  rcases ordered_plant hb (by omega) hd hx hy hxy with h | h | h | h
  · exact hf x y h.1 h.2 he
  · have := hb x h.1
    omega
  · have := hb x h.1
    omega
  · omega

theorem plant_bounded {A : Int → Prop} {H p d : Int}
    (hH : 0 ≤ H) (hb : Bounded A H) (hd : 0 < d)
    (hp : 2 * H < p) : Bounded (plant A p d) (p + d) := by
  intro x hx
  rcases hx with hx | hx | hx
  · have := hb x hx
    omega
  · omega
  · omega

/-- A list of unused distinct positive short gaps can all be realized by
pairwise disjoint planted pairs, without changing the other short gaps. -/
theorem realize_gaps (ds : List Int) :
    ∀ (A : Int → Prop) (H : Int), 0 ≤ H → Bounded A H → DiffUnique A →
      ds.Nodup → (∀ d ∈ ds, 0 < d ∧ d ≤ H ∧ GapFree A d) →
      ∃ (B : Int → Prop) (K : Int), H ≤ K ∧ Bounded B K ∧ DiffUnique B ∧
        (∀ x, A x → B x) ∧
        (∀ d ∈ ds, ∃ p, H < p ∧ B p ∧ B (p+d)) ∧
        (∀ d, 0 < d → d ≤ H → d ∉ ds → GapFree A d → GapFree B d) ∧
        (∀ d ∈ ds, ∀ e ∈ ds, d ≠ e → ∀ p q,
          B p → B (p+d) → B q → B (q+e) →
          p+d < q ∨ q+e < p) := by
  induction ds with
  | nil =>
    intro A H hH hb hs _ _
    exact ⟨A, H, by omega, hb, hs, fun _ h => h,
      by simp, (fun _ _ _ _ h => h), by simp⟩
  | cons d ds ih =>
    intro A H hH hb hs hn hf
    have hmem : d ∈ d :: ds := by simp
    obtain ⟨hd, hdH, hfree⟩ := hf d hmem
    let p := 2 * H + 1
    let A1 := plant A p d
    have hp : 2 * H < p := by omega
    have hK : H ≤ p + d := by omega
    have hn' := List.nodup_cons.mp hn
    have hrest : ∀ t ∈ ds, 0 < t ∧ t ≤ p+d ∧ GapFree A1 t := by
      intro t ht
      obtain ⟨htp, htH, htf⟩ := hf t (by simp [ht])
      have hne : t ≠ d := by
        intro h
        exact hn'.1 (h ▸ ht)
      exact ⟨htp, by omega, plant_no_other_short_gap hH hb hd hp htp htH hne htf⟩
    obtain ⟨B, K, hBK, hbb, hbs, hinc, hreal, hpres, hsep⟩ :=
      ih A1 (p+d) (by omega) (plant_bounded hH hb hd hp)
        (plant_unique hH hb hs hd hdH hp hfree) hn'.2 hrest
    refine ⟨B, K, by omega, hbb, hbs, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact hinc x (Or.inl hx)
    · intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨p, by omega, hinc p (Or.inr (Or.inl rfl)),
          hinc (p+t) (Or.inr (Or.inr rfl))⟩
      · obtain ⟨q, hq, hq1, hq2⟩ := hreal t ht
        exact ⟨q, by omega, hq1, hq2⟩
    · intro t ht htH hnot htf
      have hne : t ≠ d := by
        intro h
        exact hnot (by simp [h])
      exact hpres t ht (by omega) (fun h => hnot (by simp [h]))
        (plant_no_other_short_gap hH hb hd hp ht htH hne htf)

    · intro t ht u hu hne x y hx hxt hy hyu
      obtain ⟨htp, _, _⟩ := hf t ht
      obtain ⟨hup, _, _⟩ := hf u hu
      simp only [List.mem_cons] at ht hu
      rcases ht with rfl | ht <;> rcases hu with rfl | hu
      · exact False.elim (hne rfl)
      · obtain ⟨q, hq, hq1, hq2⟩ := hreal u hu
        have hx' := hbs x (x+t) p (p+t) hx hxt
          (hinc p (Or.inr (Or.inl rfl)))
          (hinc (p+t) (Or.inr (Or.inr rfl))) (by omega) (by omega) (by omega)
        have hy' := hbs y (y+u) q (q+u) hy hyu hq1 hq2
          (by omega) (by omega) (by omega)
        omega
      · obtain ⟨q, hq, hq1, hq2⟩ := hreal t ht
        have hy' := hbs y (y+u) p (p+u) hy hyu
          (hinc p (Or.inr (Or.inl rfl)))
          (hinc (p+u) (Or.inr (Or.inr rfl))) (by omega) (by omega) (by omega)
        have hx' := hbs x (x+t) q (q+t) hx hxt hq1 hq2
          (by omega) (by omega) (by omega)
        omega
      · exact hsep t ht u hu hne x y hx hxt hy hyu

#print axioms ordered_plant
#print axioms plant_unique
#print axioms plant_no_other_short_gap
#print axioms plant_bounded
#print axioms realize_gaps

def joinRight (A R : Int → Prop) (N x : Int) : Prop :=
  A x ∨ ∃ r, R r ∧ x = N-r

def GapDisjoint (A R : Int → Prop) : Prop :=
  ∀ x y r s, A x → A y → R r → R s →
    x < y → r < s → y-x ≠ s-r

theorem ordered_join {A R : Int → Prop} {H N x y : Int}
    (ha : Bounded A H) (hr : Bounded R H) (hN : 2*H < N)
    (hx : joinRight A R N x) (hy : joinRight A R N y) (hlt : x < y) :
    (A x ∧ A y) ∨ (A x ∧ ∃ s, R s ∧ y=N-s) ∨
    (∃ r s, R r ∧ R s ∧ x=N-r ∧ y=N-s ∧ s<r) := by
  rcases hx with hx | ⟨r, hrm, hx⟩ <;> rcases hy with hy | ⟨s, hsm, hy⟩
  · exact Or.inl ⟨hx,hy⟩
  · exact Or.inr (Or.inl ⟨hx,s,hsm,hy⟩)
  · have := hr r hrm
    have := ha y hy
    omega
  · exact Or.inr (Or.inr ⟨r,s,hrm,hsm,hx,hy,by omega⟩)

theorem join_unique {A R : Int → Prop} {H N : Int}
    (ha : Bounded A H) (hr : Bounded R H) (hN : 3*H < N)
    (hH : 0≤H) (hs : DiffUnique A) (ht : DiffUnique R)
    (hd : GapDisjoint A R) : DiffUnique (joinRight A R N) := by
  intro x y u v hx hy hu hv hxy huv he
  rcases ordered_join ha hr (by omega) hx hy hxy with h1 | h1 | h1 <;>
    rcases ordered_join ha hr (by omega) hu hv huv with h2 | h2 | h2
  · exact hs x y u v h1.1 h1.2 h2.1 h2.2 hxy huv he
  · obtain ⟨s, hsm, hv'⟩ := h2.2
    have := ha x h1.1; have := ha y h1.2; have := ha u h2.1; have := hr s hsm
    omega
  · obtain ⟨r,s,hrm,hsm,hu',hv',hrs⟩ := h2
    exact False.elim (hd x y s r h1.1 h1.2 hsm hrm hxy hrs (by omega))
  · obtain ⟨s,hsm,hy'⟩ := h1.2
    have := ha x h1.1; have := ha u h2.1; have := ha v h2.2; have := hr s hsm
    omega
  · obtain ⟨r,hrm,hy'⟩ := h1.2
    obtain ⟨s,hsm,hv'⟩ := h2.2
    by_cases h : x=u
    · omega
    by_cases hlt : x<u
    · exact False.elim (hd x u s r h1.1 h2.1 hsm hrm hlt (by omega) (by omega))
    · exact False.elim (hd u x r s h2.1 h1.1 hrm hsm (by omega) (by omega) (by omega))
  · obtain ⟨s,hsm,hy'⟩ := h1.2
    obtain ⟨r,t,hrm,htm,hu',hv',hrt⟩ := h2
    have := ha x h1.1; have := hr s hsm; have := hr r hrm; have := hr t htm
    omega
  · obtain ⟨r,s,hrm,hsm,hx',hy',hrs⟩ := h1
    exact False.elim (hd u v s r h2.1 h2.2 hsm hrm huv hrs (by omega))
  · obtain ⟨r,s,hrm,hsm,hx',hy',hrs⟩ := h1
    obtain ⟨t,htm,hv'⟩ := h2.2
    have := ha u h2.1; have := hr r hrm; have := hr s hsm; have := hr t htm
    omega
  · obtain ⟨r,s,hrm,hsm,hx',hy',hrs⟩ := h1
    obtain ⟨t,w,htm,hwm,hu',hv',htw⟩ := h2
    have h := ht s r w t hsm hrm hwm htm hrs htw (by omega)
    omega

/-- Every finite list of distinct escaped seam distances can be realized by
separated bulk owners after choosing a sufficiently large modulus. The
endpoint offset sets remain unchanged. No near-extremal density is assumed. -/
theorem realize_seams (L R : Int → Prop) (H : Int) (ds : List Int)
    (hH : 0≤H) (hl : Bounded L H) (hr : Bounded R H)
    (hL : DiffUnique L) (hR : DiffUnique R) (hLR : GapDisjoint L R)
    (hn : ds.Nodup)
    (hg : ∀ d ∈ ds, 0<d ∧ d≤H ∧ GapFree L d ∧ GapFree R d)
    (hseam : ∀ d ∈ ds, ∃ a r, L a ∧ R r ∧ d=a+r) :
    ∃ (B : Int → Prop) (K N : Int), H≤K ∧ 3*K<N ∧ Bounded B K ∧
      DiffUnique (joinRight B R N) ∧ (∀ x, L x → B x) ∧
      (∀ d ∈ ds, ∃ a r p, L a ∧ R r ∧ H<p ∧ B p ∧ B (p+d) ∧
        p+a+N=(p+d)+(N-r)) ∧
      (∀ d ∈ ds, ∀ e ∈ ds, d≠e → ∀ p q,
        B p → B (p+d) → B q → B (q+e) → p+d<q ∨ q+e<p) := by
  obtain ⟨B,K,hK,hb,hs,hi,hreal,hpres,hsep⟩ :=
    realize_gaps ds L H hH hl hL hn (fun d hd =>
      let h := hg d hd
      ⟨h.1,h.2.1,h.2.2.1⟩)
  have hBR : GapDisjoint B R := by
    intro x y r s hx hy hrr hrs hxy hrs' he
    have hpos : 0<s-r := by omega
    have hsh : s-r≤H := by
      have := hr r hrr
      have := hr s hrs
      omega
    have hnot : s-r ∉ ds := by
      intro hm
      exact (hg (s-r) hm).2.2.2 r s hrr hrs rfl
    have hfree : GapFree L (s-r) := by
      intro u v hu hv he'
      exact hLR u v r s hu hv hrr hrs (by omega) hrs' he'
    exact hpres (s-r) hpos hsh hnot hfree x y hx hy he
  let N := 3*K+1
  have hrK : Bounded R K := by
    intro r hm
    have := hr r hm
    omega
  refine ⟨B,K,N,hK,by omega,hb,join_unique hb hrK (by omega)
    (by omega) hs hR hBR,hi,?_,hsep⟩
  intro d hd
  obtain ⟨a,r,ha,hr',he⟩ := hseam d hd
  obtain ⟨p,hp,hp1,hp2⟩ := hreal d hd
  exact ⟨a,r,p,ha,hr',hp,hp1,hp2,by omega⟩

#print axioms ordered_join
#print axioms join_unique
#print axioms realize_seams

end SidonDisjointOwners
