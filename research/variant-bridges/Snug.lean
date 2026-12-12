import Init

/-! Erdős 123, two-base variant. Strictly snug subsets in possibly
different windows. The odd base need not be prime. -/
namespace Snug
set_option maxHeartbeats 1000000

def Power (x : Nat) : Prop := ∃ a : Nat, x = 2^a
def Smooth (q x : Nat) : Prop := ∃ a b : Nat, x = 2^a * q^b

/-- A lower bound on nontrivial powers of two returning to 1 modulo q. -/
def Gap (q D : Nat) : Prop :=
  ∀ e : Nat, 0 < e → 2^e % q = 1 → D ≤ 2^e

theorem default_gap (q : Nat) : Gap q (q+1) := by
  intro e he h
  have hp := Nat.pow_lt_pow_right (a:=2) (by decide) he
  rw [Nat.pow_zero] at hp
  by_cases hl : 2^e < q
  · rw [Nat.mod_eq_of_lt hl] at h
    omega
  by_cases ha : 2^e = q
  · rw [ha,Nat.mod_self] at h
    omega
  omega

private theorem halve {x y q : Nat} (ho : q%2 = 1) (h : (2*x)%q = (2*y)%q) :
    x%q = y%q := by
  have e : (q/2+1)*2 = q+1 := by omega
  have g : ((q/2+1)*(2*x))%q = ((q/2+1)*(2*y))%q := by
    rw [Nat.mul_mod, h, ← Nat.mul_mod]
  rw [← Nat.mul_assoc, ← Nat.mul_assoc, e, Nat.add_mul, Nat.add_mul,
    Nat.one_mul, Nat.one_mul, Nat.mul_add_mod, Nat.mul_add_mod] at g
  exact g

private theorem cancel_power {x y q : Nat} (ho : q%2 = 1) (a : Nat)
    (h : (2^a*x)%q = (2^a*y)%q) : x%q = y%q := by
  induction a with
  | zero => simpa using h
  | succ a ih =>
    rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_assoc] at h
    exact ih (halve ho h)

private theorem nonzero {q : Nat} (hq : 1 < q) (ho : q%2 = 1) (a : Nat) :
    2^a%q ≠ 0 := by
  intro h
  have hh := cancel_power (x:=1) (y:=0) ho a (by simpa using h)
  rw [Nat.mod_eq_of_lt hq,Nat.zero_mod] at hh
  omega

private theorem gap_le {q D a b : Nat} (hq : 1 < q) (ho : q%2 = 1)
    (hg : Gap q D) (hab : a < b) (h : 2^a%q = 2^b%q) : D * 2^a ≤ 2^b := by
  have he : 2^b = 2^a * 2^(b-a) := by rw [← Nat.pow_add]; congr 1; omega
  rw [he] at h
  have hc := cancel_power (x:=1) (y:=2^(b-a)) ho a (by simpa using h)
  rw [Nat.mod_eq_of_lt hq] at hc
  rw [he,Nat.mul_comm D]
  exact Nat.mul_le_mul_left _ (hg _ (by omega) hc.symm)

theorem digit {q D x y : Nat} (hq : 1 < q) (ho : q%2 = 1) (hg : Gap q D)
    (hx : Power x) (hy : Power y) (h : x%q = y%q)
    (hxy : x < D*y) (hyx : y < D*x) : x = y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  rcases Nat.lt_trichotomy a b with h1|h1|h1
  · have := gap_le hq ho hg h1 h
    omega
  · rw [h1]
  · have := gap_le hq ho hg h1 h.symm
    omega

/-- One term per column within each individual strict window. -/
theorem same_column {a b c q : Nat} (h : 2^a*q^c < 2*(2^b*q^c))
    (h' : 2^b*q^c < 2*(2^a*q^c)) : a = b := by
  have aux : ∀ i j : Nat, i < j → 2*(2^i*q^c) ≤ 2^j*q^c := by
    intro i j hij
    rw [← Nat.mul_assoc,← Nat.pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hij)
  rcases Nat.lt_trichotomy a b with he|he|he
  · exact False.elim (Nat.not_le_of_lt h' (aux _ _ he))
  · exact he
  · exact False.elim (Nat.not_le_of_lt h (aux _ _ he))

def Tight (q : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ (∀ x ∈ A, Smooth q x) ∧ ∀ x ∈ A, ∀ y ∈ A, x < 2*y

def Cross (D : Nat) (A B : List Nat) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x < D*y

def unitDigit (d : Nat) : List Nat := if d = 0 then [] else [d]

def Split (q : Nat) (A : List Nat) (d : Nat) (T : List Nat) : Prop :=
  (d = 0 ∨ Power d) ∧ A.Perm (unitDigit d ++ T.map (q * ·)) ∧
    (∀ t ∈ T, Smooth q t)

private theorem digit_mem {q d : Nat} {A T : List Nat} (h : Split q A d T)
    (hd : d ≠ 0) : d ∈ A := by
  exact h.2.1.mem_iff.mpr (by simp [unitDigit,hd])

private theorem tail_mem {q d : Nat} {A T : List Nat} (h : Split q A d T)
    {t : Nat} (ht : t ∈ T) : q*t ∈ A := by
  exact h.2.1.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨t,ht,rfl⟩))

private theorem decompose {q : Nat} {A : List Nat} (h : Tight q A) :
    ∃ d T, Split q A d T := by
  induction A with
  | nil => exact ⟨0,[],Or.inl rfl,List.Perm.refl _,by simp⟩
  | cons x xs ih =>
    obtain ⟨hn,hs,hc⟩ := h
    obtain ⟨hne,hnd⟩ := List.nodup_cons.mp hn
    have ht : Tight q xs :=
      ⟨hnd,fun t ht => hs t (List.mem_cons_of_mem _ ht),
        fun a ha b hb => hc a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
    obtain ⟨d,T,hd⟩ := ih ht
    obtain ⟨a,b,he⟩ := hs x (by simp)
    cases b with
    | zero =>
      simp only [Nat.pow_zero,Nat.mul_one] at he
      have dz : d = 0 := by
        by_cases h0 : d = 0
        · exact h0
        have hm := digit_mem hd h0
        obtain ⟨u,hu⟩ := hd.1.resolve_left h0
        have h1 := hc x (by simp) d (by simp [hm])
        have h2 := hc d (by simp [hm]) x (by simp)
        rw [he,hu] at h1 h2
        have heq : a = u := same_column (q:=q) (c:=0) (by simpa using h1) (by simpa using h2)
        have : x = d := by rw [he,hu,heq]
        exact False.elim (hne (this ▸ hm))
      have hx : x ≠ 0 := by rw [he]; exact Nat.ne_of_gt (Nat.pow_pos (by decide))
      refine ⟨x,T,Or.inr ⟨a,he⟩,?_,hd.2.2⟩
      have hp := hd.2.1
      rw [dz] at hp
      simpa [unitDigit,hx] using List.Perm.cons x hp
    | succ b =>
      let t := 2^a*q^b
      have ex : x = q*t := by
        rw [he,Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ q]
      refine ⟨d,t::T,hd.1,?_,?_⟩
      · rw [List.map_cons,ex]
        exact (List.Perm.cons _ hd.2.1).trans List.perm_middle.symm
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|h'
        · exact ⟨a,b,rfl⟩
        · exact hd.2.2 _ h'

private theorem nodup_map_inv {f : Nat → Nat} {A : List Nat} (h : (A.map f).Nodup) :
    A.Nodup := by
  induction A with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun hm => h.1 (List.mem_map.mpr ⟨_,hm,rfl⟩),ih h.2⟩

private theorem tail_tight {q d : Nat} {A T : List Nat} (h : Tight q A)
    (s : Split q A d T) : Tight q T := by
  have hn := (List.nodup_append.mp (h.1.perm s.2.1)).2.1
  refine ⟨nodup_map_inv hn,s.2.2,fun a ha b hb => ?_⟩
  have hs := h.2.2 _ (tail_mem s ha) _ (tail_mem s hb)
  rw [Nat.mul_left_comm 2 q] at hs
  exact Nat.lt_of_mul_lt_mul_left hs

private theorem tail_cross {D q d e : Nat} {A B T U : List Nat} (h : Cross D A B)
    (s : Split q A d T) (s' : Split q B e U) : Cross D T U := by
  intro a ha b hb
  have hs := h _ (tail_mem s ha) _ (tail_mem s' hb)
  rw [Nat.mul_left_comm D q] at hs
  exact Nat.lt_of_mul_lt_mul_left hs

private theorem value {q d : Nat} {A T : List Nat} (h : Split q A d T) :
    A.sum = d + q*T.sum := by
  have h1 : (unitDigit d).sum = d := by
    by_cases hd : d = 0 <;> simp [unitDigit,hd]
  have mul (L : List Nat) : (L.map (q * ·)).sum = q*L.sum := by
    induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.mul_add]
  rw [h.2.1.sum_nat,List.sum_append,h1,mul]

private theorem empty {q : Nat} {A : List Nat} (h : Tight q A) (hz : A.sum = 0) :
    A = [] := by
  cases A with
  | nil => rfl
  | cons a l =>
    have := h.2.2 a (by simp) a (by simp)
    rw [List.sum_cons] at hz
    omega

private theorem matched {D q d e : Nat} {A B T U : List Nat} (hq : 1 < q)
    (ho : q%2 = 1) (hg : Gap q D) (h : Cross D A B) (h' : Cross D B A)
    (s : Split q A d T) (t : Split q B e U) (he : A.sum = B.sum) : d = e := by
  have hc : d%q = e%q := by
    have := congrArg (· % q) he
    rwa [value s,value t,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at this
  by_cases hd : d = 0
  · rcases t.1 with hz|⟨b,hb⟩
    · exact hd.trans hz.symm
    · rw [hd,hb,Nat.zero_mod] at hc
      exact False.elim (nonzero hq ho b hc.symm)
  by_cases ht : e = 0
  · obtain ⟨a,ha⟩ := s.1.resolve_left hd
    rw [ht,ha,Nat.zero_mod] at hc
    exact False.elim (nonzero hq ho a hc)
  exact digit hq ho hg (s.1.resolve_left hd) (t.1.resolve_left ht) hc
    (h _ (digit_mem s hd) _ (digit_mem t ht))
    (h' _ (digit_mem t ht) _ (digit_mem s hd))

/-- The minima need not agree. Individual windows are strict and the
joint diameter is bounded by a modular return threshold. -/
theorem injection {q D : Nat} (hq : 1 < q) (ho : q%2 = 1) (hg : Gap q D)
    {A B : List Nat} (ha : Tight q A) (hb : Tight q B)
    (hab : Cross D A B) (hba : Cross D B A) (he : A.sum = B.sum) : A.Perm B := by
  suffices ∀ n : Nat, ∀ A B : List Nat, Tight q A → Tight q B →
      Cross D A B → Cross D B A → A.sum = B.sum → A.sum = n → A.Perm B from
    this _ A B ha hb hab hba he rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L M hl hm hlm hml hsum hn
    by_cases hz : n = 0
    · rw [empty hl (by omega),empty hm (by omega)]
    obtain ⟨d,T,s⟩ := decompose hl
    obtain ⟨e,U,t⟩ := decompose hm
    have hd := matched hq ho hg hlm hml s t hsum
    have hv := value s
    have hw := value t
    have heq : T.sum = U.sum := Nat.mul_left_cancel (show 0 < q by omega)
      (by omega : q*T.sum = q*U.sum)
    have ht : T.sum < n := by
      have := Nat.mul_le_mul_right T.sum (show 2 ≤ q by omega)
      omega
    have hp := ih _ ht T U (tail_tight hl s) (tail_tight hm t)
      (tail_cross hlm s t) (tail_cross hml t s) heq rfl
    apply s.2.1.trans
    apply List.Perm.trans _ t.2.1.symm
    rw [hd]
    exact (hp.map (q * ·)).append_left _

def Window (q m : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ m ∈ A ∧ ∀ x ∈ A, Smooth q x ∧ m ≤ x ∧ x < 2*m

private theorem tight_of_window {q m : Nat} {A : List Nat} (h : Window q m A) :
    Tight q A := by
  refine ⟨h.1,fun x hx => (h.2.2 x hx).1,fun x hx y hy => ?_⟩
  have := (h.2.2 x hx).2.2
  have := (h.2.2 y hy).2.1
  omega

private theorem cross_of_window {q D m n : Nat} {A B : List Nat}
    (ha : Window q m A) (hb : Window q n B) (h : 2*m ≤ D*n) : Cross D A B := by
  intro x hx y hy
  have := (ha.2.2 x hx).2.2
  have := Nat.mul_le_mul_left D (hb.2.2 y hy).2.1
  omega

theorem simultaneous {q D m n : Nat} (hq : 1 < q) (ho : q%2 = 1) (hg : Gap q D)
    {A B : List Nat} (ha : Window q m A) (hb : Window q n B)
    (hab : 2*m ≤ D*n) (hba : 2*n ≤ D*m) (he : A.sum = B.sum) :
    m = n ∧ A.Perm B := by
  have hp := injection hq ho hg (tight_of_window ha) (tight_of_window hb)
    (cross_of_window ha hb hab) (cross_of_window hb ha hba) he
  have h1 := (ha.2.2 n (hp.mem_iff.mpr hb.2.1)).2.1
  have h2 := (hb.2.2 m (hp.mem_iff.mp ha.2.1)).2.1
  exact ⟨by omega,hp⟩

theorem dyadic {m n U : Nat} {A B : List Nat} (ha : Window 3 m A) (hb : Window 3 n B)
    (hm : U ≤ m) (hm' : m ≤ 2*U) (hn : U ≤ n) (hn' : n ≤ 2*U)
    (he : A.sum = B.sum) : m = n ∧ A.Perm B := by
  exact simultaneous (q:=3) (by decide) (by decide) (default_gap 3)
    ha hb (by omega) (by omega) he

#print axioms injection
#print axioms simultaneous
#print axioms dyadic
/-- An improved modular gap for base five. -/
theorem gap_five : Gap 5 16 := by
  intro e he h
  by_cases h4 : 4 ≤ e
  · exact Nat.pow_le_pow_right (n:=2) (by decide) h4
  have : e = 1 ∨ e = 2 ∨ e = 3 := by omega
  rcases this with rfl|rfl|rfl <;> contradiction

theorem five {m n : Nat} {A B : List Nat} (ha : Window 5 m A) (hb : Window 5 n B)
    (hm : m ≤ 8*n) (hn : n ≤ 8*m) (he : A.sum = B.sum) : m = n ∧ A.Perm B := by
  exact simultaneous (by decide) (by decide) gap_five ha hb (by omega) (by omega) he

/-- With weak endpoints the minima 2 and 3 lie in the same dyadic band. -/
theorem weak_collision :
    [2,3,4].sum = [3,6].sum ∧ ¬ ([2,3,4] : List Nat).Perm [3,6] ∧
    2^1*3^0 + 2^0*3^1 + 2^2*3^0 = 2^0*3^1 + 2^1*3^1 := by
  refine ⟨rfl,fun hp => ?_,rfl⟩
  have := hp.length_eq
  contradiction

private theorem map_unique {L : List Nat} {f : Nat → Nat} (h : L.Nodup)
    (hf : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hl (fun a ha b hb => hf a (by simp [ha]) b (by simp [hb]))⟩
    intro hm
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hm
    have heq := hf y (by simp [hy]) x (by simp) he
    exact hn (heq ▸ hy)

def choices : List Nat → List Nat
  | [] => [0]
  | a :: L => choices L ++ (choices L).map (a + ·)

theorem choices_length (L : List Nat) : (choices L).length = 2^L.length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [choices,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

private theorem choice_spec {L : List Nat} (h : L.Nodup) {v : Nat} (hv : v ∈ choices L) :
    ∃ A : List Nat, A.Nodup ∧ A ⊆ L ∧ A.sum = v := by
  induction L generalizing v with
  | nil =>
    simp [choices] at hv
    exact ⟨[],by simp,by simp,by simp [hv]⟩
  | cons a L ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp h
    rw [choices,List.mem_append] at hv
    rcases hv with h1 | h1
    · obtain ⟨A,ha,hs,he⟩ := ih hl h1
      exact ⟨A,ha,fun _ hx => List.mem_cons_of_mem _ (hs hx),he⟩
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h1
      obtain ⟨A,ha,hs,he⟩ := ih hl hw
      refine ⟨a::A,List.nodup_cons.mpr ⟨fun hm => hn (hs hm),ha⟩,?_,by rw [List.sum_cons,he]⟩
      intro x hx
      rcases List.mem_cons.mp hx with h'|h'
      · exact List.mem_cons.mpr (Or.inl h')
      · exact List.mem_cons.mpr (Or.inr (hs h'))

def Inside (q U : Nat) (A : List Nat) : Prop :=
  A.Nodup ∧ ∀ x ∈ A, Smooth q x ∧ U ≤ x ∧ x < 2*U

private theorem tight_sub {q m : Nat} {M A : List Nat}
    (h : Inside q m M) (ha : A.Nodup) (hs : A ⊆ M) : Tight q A := by
  refine ⟨ha,fun x hx => (h.2 x (hs hx)).1,fun x hx y hy => ?_⟩
  have := (h.2 x (hs hx)).2.2
  have := (h.2 y (hs hy)).2.1
  omega

private theorem cross_sub {q m : Nat} {M A B : List Nat}
    (hq : 1 < q) (h : Inside q m M) (hs : A ⊆ M) (ht : B ⊆ M) : Cross (q+1) A B := by
  intro x hx y hy
  have := (h.2 x (hs hx)).2.2
  have := (h.2 y (ht hy)).2.1
  have := Nat.mul_le_mul_right y (show 2 ≤ q+1 from by omega)
  omega

theorem choices_distinct {q m : Nat} {M : List Nat} (hq : 1 < q) (ho : q%2 = 1)
    (h : Inside q m M) : (choices M).Nodup := by
  induction M with
  | nil => simp [choices]
  | cons x L ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp h.1
    have ht := ih ⟨hl,fun a ha => h.2 a (by simp [ha])⟩
    rw [choices,List.nodup_append]
    refine ⟨ht,map_unique ht (fun _ _ _ _ he => Nat.add_left_cancel he),?_⟩
    intro a ha b hb he
    obtain ⟨c,hc,hcb⟩ := List.mem_map.mp hb
    obtain ⟨A,na,sa,ea⟩ := choice_spec hl ha
    obtain ⟨C,nc,sc,ec⟩ := choice_spec hl hc
    have sa' : A ⊆ x::L := fun _ hm => List.mem_cons_of_mem _ (sa hm)
    have sc' : x::C ⊆ x::L := by
      intro y hy
      exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (fun h' => sc h'))
    have nc' := List.nodup_cons.mpr (show x ∉ C ∧ C.Nodup from ⟨fun hm => hn (sc hm),nc⟩)
    have eq : A.sum = (x::C).sum := by rw [ea,List.sum_cons,ec,hcb,he]
    have hp := injection hq ho (default_gap q) (tight_sub h na sa') (tight_sub h nc' sc')
      (cross_sub hq h sa' sc') (cross_sub hq h sc' sa') eq
    exact hn (sa (hp.mem_iff.mpr (by simp)))

#print axioms gap_five
#print axioms five
#print axioms weak_collision
#print axioms choices_length
#print axioms choices_distinct
/-- Rotate a dyadic interval so m becomes the first term. -/
def move (m x : Nat) := if x < m then 2*x else x
def others (M : List Nat) (m : Nat) := (M.erase m).map (move m)
def row (M : List Nat) (m : Nat) := (choices (others M m)).map (m + ·)

private theorem moved {q U m : Nat} {M : List Nat} (h : Inside q U M) (hm : m ∈ M) :
    Inside q m (others M m) ∧ m ∉ others M m := by
  have h1 := (h.2 m hm).2
  have hf : ∀ x ∈ M.erase m, Smooth q (move m x) ∧ m < move m x ∧ move m x < 2*m := by
    intro x hx
    have he : x ≠ m := by intro e; exact h.1.not_mem_erase (e ▸ hx)
    obtain ⟨hs,hlo,hhi⟩ := h.2 x (List.mem_of_mem_erase hx)
    unfold move
    split
    · obtain ⟨a,b,ha⟩ := hs
      exact ⟨⟨a+1,b,by rw [ha,Nat.pow_succ',Nat.mul_assoc]⟩,by omega,by omega⟩
    · exact ⟨hs,by omega,by omega⟩
  unfold others
  refine ⟨⟨map_unique (h.1.erase m) ?_,?_⟩,?_⟩
  · intro x hx y hy he
    have := (h.2 x (List.mem_of_mem_erase hx)).2
    have := (h.2 y (List.mem_of_mem_erase hy)).2
    unfold move at he
    split at he <;> split at he <;> omega
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hs,hlo,hhi⟩ := hf x hx
    exact ⟨hs,by omega,hhi⟩
  · intro hy
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hy
    have := (hf x hx).2.1
    omega

private theorem sum_bound {A : List Nat} {b : Nat} (h : ∀ x ∈ A, x ≤ b) :
    A.sum ≤ b*A.length := by
  induction A with
  | nil => simp
  | cons a A ih =>
    have := h a (by simp)
    have := ih (fun x hx => h x (by simp [hx]))
    rw [List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

private theorem row_spec {q U m v : Nat} {M : List Nat} (h : Inside q U M)
    (hm : m ∈ M) (hv : v ∈ row M m) :
    ∃ A, Window q m A ∧ A.sum = v ∧ 0 < v ∧ v ≤ 4*U*M.length := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  obtain ⟨hi,hn⟩ := moved h hm
  obtain ⟨A,hA,hs,he⟩ := choice_spec hi.1 ha
  obtain ⟨hsm,hl,hh⟩ := h.2 m hm
  have hlen := hA.length_le_of_subset hs
  rw [others,List.length_map,List.length_erase_of_mem hm] at hlen
  have hpos : 0 < M.length := by
    cases M with
    | nil => simp at hm
    | cons => simp
  have hw : Window q m (m::A) := by
    refine ⟨List.nodup_cons.mpr ⟨fun hx => hn (hs hx),hA⟩,by simp,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h'
    · exact ⟨hsm,by omega,by omega⟩
    · exact hi.2 _ (hs h')
  have hb := sum_bound (A:=m::A) (b:=4*U) (fun x hx => by
    have := (hw.2.2 x hx).2.2
    omega)
  have hb' := Nat.mul_le_mul_left (4*U) (show (m::A).length ≤ M.length by
    rw [List.length_cons]; omega)
  rw [List.sum_cons,he] at hb
  exact ⟨m::A,hw,by rw [List.sum_cons,he],by omega,by omega⟩

private theorem row_disjoint {q U m n : Nat} {M : List Nat} (hq : 1 < q)
    (ho : q%2 = 1) (h : Inside q U M) (hm : m ∈ M) (hn : n ∈ M)
    {v : Nat} (ha : v ∈ row M m) (hb : v ∈ row M n) : m = n := by
  obtain ⟨A,hA,eA,_⟩ := row_spec h hm ha
  obtain ⟨B,hB,eB,_⟩ := row_spec h hn hb
  have h1 := (h.2 m hm).2
  have h2 := (h.2 n hn).2
  have := Nat.mul_le_mul_right n (show 4 ≤ q+1 by omega)
  have := Nat.mul_le_mul_right m (show 4 ≤ q+1 by omega)
  exact (simultaneous hq ho (default_gap q) hA hB (by omega) (by omega)
    (eA.trans eB.symm)).1

theorem pack {q U : Nat} {M : List Nat} (hq : 1 < q) (ho : q%2 = 1)
    (h : Inside q U M) :
    (M.flatMap (row M)).Nodup ∧
    (M.flatMap (row M)).length = M.length * 2^(M.length-1) ∧
    ∀ v ∈ M.flatMap (row M), 0 < v ∧ v ≤ 4*U*M.length ∧
      ∃ m A, m ∈ M ∧ Window q m A ∧ A.sum = v := by
  have aux : ∀ L : List Nat, L.Nodup → L ⊆ M →
      (L.flatMap (row M)).Nodup ∧
      (L.flatMap (row M)).length = L.length * 2^(M.length-1) := by
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      intro hn hs
      obtain ⟨hxl,hl⟩ := List.nodup_cons.mp hn
      have hx : x ∈ M := hs (by simp)
      have hs' : L ⊆ M := fun _ ht => hs (List.mem_cons_of_mem _ ht)
      obtain ⟨ht,he⟩ := ih hl hs'
      rw [List.flatMap_cons,List.nodup_append,List.length_append,he]
      refine ⟨⟨?_,ht,?_⟩,?_⟩
      · exact map_unique (choices_distinct hq ho (moved h hx).1)
          (fun _ _ _ _ e => Nat.add_left_cancel e)
      · intro a ha b hb hab
        obtain ⟨y,hy,hb'⟩ := List.mem_flatMap.mp hb
        have := row_disjoint hq ho h hx (hs' hy) ha (hab.symm ▸ hb')
        exact hxl (this ▸ hy)
      · rw [row,List.length_map,choices_length,others,List.length_map,
          List.length_erase_of_mem hx,List.length_cons,Nat.succ_mul,Nat.add_comm]
  obtain ⟨hn,hl⟩ := aux M h.1 (fun _ hx => hx)
  refine ⟨hn,hl,fun v hv => ?_⟩
  obtain ⟨m,hm,ha⟩ := List.mem_flatMap.mp hv
  obtain ⟨A,hA,eA,h1,h2⟩ := row_spec h hm ha
  exact ⟨h1,h2,m,A,hm,hA,eA⟩

#print axioms pack
private theorem raise_to_window {w U : Nat} (hw : 0 < w) (hlt : w < 2*U) :
    ∃ a : Nat, U ≤ 2^a*w ∧ 2^a*w < 2*U := by
  suffices ∀ n : Nat, ∀ x : Nat, 0 < x → x < 2*U → U-x = n →
      ∃ a : Nat, U ≤ 2^a*x ∧ 2^a*x < 2*U from this _ w hw hlt rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x hx hl he
    by_cases h : U ≤ x
    · exact ⟨0,by simpa,by simpa⟩
    obtain ⟨a,ha,hb⟩ := ih (U-2*x) (by omega) (2*x) (by omega) (by omega) rfl
    exact ⟨a+1,by rwa [Nat.pow_succ,Nat.mul_assoc],by rwa [Nat.pow_succ,Nat.mul_assoc]⟩

private theorem diff_columns {q : Nat} (hq : 1 < q) (ho : q%2 = 1)
    {a b c d : Nat} (h : c < d) : 2^a*q^c ≠ 2^b*q^d := by
  intro he
  have e : q^d = q^(d-c)*q^c := by rw [← Nat.pow_add]; congr 1; omega
  rw [e,← Nat.mul_assoc] at he
  have heq := Nat.mul_right_cancel (show 0 < q^c by exact Nat.pow_pos (by omega)) he
  have hd : q ∣ 2^a := by
    rw [heq]
    have hd' := Nat.pow_dvd_pow q (show 1 ≤ d-c by omega)
    rw [Nat.pow_one] at hd'
    exact Nat.dvd_trans hd' (Nat.dvd_mul_left _ _)
  exact nonzero hq ho a (Nat.mod_eq_zero_of_dvd hd)

theorem supply {q U : Nat} (hq : 1 < q) (ho : q%2 = 1) (L : Nat)
    (hl : q^L < 2*U) :
    ∃ M, Inside q U M ∧ M.length = L+1 ∧
      (∀ x ∈ M, ∃ a b : Nat, b ≤ L ∧ x = 2^a*q^b) ∧
      ∀ b, b ≤ L → ∃ a : Nat, 2^a*q^b ∈ M := by
  induction L with
  | zero =>
    obtain ⟨a,h1,h2⟩ := raise_to_window (by simp : 0 < q^0) hl
    refine ⟨[2^a*q^0],⟨by simp,?_⟩,rfl,?_,?_⟩
    · intro x hx
      rw [List.mem_singleton] at hx
      exact ⟨⟨a,0,hx⟩,hx.symm ▸ h1,hx.symm ▸ h2⟩
    · intro x hx
      exact ⟨a,0,by decide,List.mem_singleton.mp hx⟩
    · intro b hb
      exact ⟨a,by rw [show b = 0 by omega]; simp⟩
  | succ L ih =>
    have hlt := Nat.pow_lt_pow_right hq (Nat.lt_succ_self L)
    obtain ⟨M,hM,hm,hb,hfull⟩ := ih (Nat.lt_trans hlt hl)
    obtain ⟨a,h1,h2⟩ := raise_to_window (show 0 < q^(L+1) from Nat.pow_pos (by omega)) hl
    let w := 2^a*q^(L+1)
    have hn : w ∉ M := by
      intro h
      obtain ⟨i,j,hj,he⟩ := hb w h
      exact diff_columns hq ho (a:=i) (b:=a) (c:=j) (d:=L+1) (by omega) he.symm
    refine ⟨w::M,⟨List.nodup_cons.mpr ⟨hn,hM.1⟩,?_⟩,by rw [List.length_cons,hm],?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with he|he
      · subst x; exact ⟨⟨a,L+1,rfl⟩,h1,h2⟩
      · exact hM.2 x he
    · intro x hx
      rcases List.mem_cons.mp hx with he|he
      · exact ⟨a,L+1,by omega,he⟩
      · obtain ⟨i,j,hj,e⟩ := hb x he
        exact ⟨i,j,by omega,e⟩
    · intro b hb'
      by_cases hl' : b = L+1
      · exact ⟨a,by rw [hl']; exact List.mem_cons.mpr (Or.inl rfl)⟩
      obtain ⟨i,hi⟩ := hfull b (by omega)
      exact ⟨i,List.mem_cons_of_mem _ hi⟩

/-- A finite lower bound with the factor L+1 across different minima.
No distribution assumptions or hidden constants. -/
theorem many {q U L : Nat} (hq : 1 < q) (ho : q%2 = 1) (hl : q^L < 2*U) :
    ∃ S : List Nat, S.Nodup ∧ S.length = (L+1)*2^L ∧
      ∀ v ∈ S, 0 < v ∧ v ≤ 4*U*(L+1) ∧
        ∃ m A, U ≤ m ∧ m < 2*U ∧ Window q m A ∧ A.sum = v := by
  obtain ⟨M,hM,hm,_⟩ := supply hq ho L hl
  obtain ⟨hn,he,hv⟩ := pack hq ho hM
  refine ⟨_,hn,by rwa [hm,Nat.add_sub_cancel] at he,fun v h => ?_⟩
  obtain ⟨h1,h2,m,A,hmem,hw,ha⟩ := hv v h
  rw [hm] at h2
  exact ⟨h1,h2,m,A,(hM.2 m hmem).2.1,(hM.2 m hmem).2.2,hw,ha⟩

theorem example_81 :
    ∃ S : List Nat, S.Nodup ∧ S.length = 80 ∧
      ∀ v ∈ S, 0 < v ∧ v ≤ 820 ∧
        ∃ m A, 41 ≤ m ∧ m < 82 ∧ Window 3 m A ∧ A.sum = v :=
  many (q:=3) (U:=41) (L:=4) (by decide) (by decide) (by decide)

#print axioms supply
#print axioms many
#print axioms example_81
def Full (q U : Nat) (M : List Nat) : Prop :=
  Inside q U M ∧ ∀ x, Smooth q x → U ≤ x → x < 2*U → x ∈ M

theorem full_window {q U L : Nat} (hq : 1 < q) (ho : q%2 = 1)
    (hl : q^L < 2*U) (hu : 2*U ≤ q^(L+1)) :
    ∃ M, Full q U M ∧ M.length = L+1 := by
  obtain ⟨M,hM,hm,_,hfull⟩ := supply hq ho L hl
  refine ⟨M,⟨hM,?_⟩,hm⟩
  rintro x ⟨a,b,rfl⟩ hx hx'
  have hb : b ≤ L := by
    apply Nat.le_of_not_lt
    intro e
    have hle : q^(L+1) ≤ q^b := Nat.pow_le_pow_right (n:=q) (by omega) e
    have := Nat.le_mul_of_pos_left (q^b) (show 0 < 2^a by exact Nat.pow_pos (by decide))
    omega
  obtain ⟨i,hi⟩ := hfull b hb
  have := (hM.2 _ hi).2
  have he : a = i := same_column (q:=q) (c:=b) (by omega) (by omega)
  rwa [he]

private theorem choice_complete {A L : List Nat} (hn : A.Nodup) (hs : A ⊆ L) :
    A.sum ∈ choices L := by
  induction L generalizing A with
  | nil =>
    rw [List.eq_nil_of_subset_nil hs]
    simp [choices]
  | cons x L ih =>
    rw [choices,List.mem_append]
    by_cases h : x ∈ A
    · right
      have hsub : A.erase x ⊆ L := by
        intro y hy
        rcases List.mem_cons.mp (hs (List.mem_of_mem_erase hy)) with e | e
        · exact False.elim (hn.not_mem_erase (e ▸ hy))
        · exact e
      refine List.mem_map.mpr ⟨_,ih (hn.erase _) hsub,?_⟩
      exact (List.perm_cons_erase h).sum_nat.symm
    · left
      apply ih hn
      intro y hy
      rcases List.mem_cons.mp (hs hy) with e|e
      · exact False.elim (h (e ▸ hy))
      · exact e

theorem fixed_minimum {q m L : Nat} (hq : 1 < q) (ho : q%2 = 1) (hm : Smooth q m)
    (hl : q^L < 2*m) (hu : 2*m ≤ q^(L+1)) :
    ∃ S : List Nat, S.Nodup ∧ S.length = 2^L ∧
      ∀ v, v ∈ S ↔ ∃ A, Window q m A ∧ A.sum = v := by
  obtain ⟨M,hM,hn⟩ := full_window hq ho hl hu
  have hm' := hM.2 m hm (by omega) (by omega)
  have hrest : Inside q m (M.erase m) :=
    ⟨hM.1.1.erase _,fun x hx => hM.1.2 x (List.mem_of_mem_erase hx)⟩
  refine ⟨(choices (M.erase m)).map (m + ·),
    map_unique (choices_distinct hq ho hrest) (fun _ _ _ _ e => Nat.add_left_cancel e),
    by rw [List.length_map,choices_length,List.length_erase_of_mem hm',hn,Nat.add_sub_cancel],
    fun v => ?_⟩
  constructor
  · intro h
    obtain ⟨u,hu',rfl⟩ := List.mem_map.mp h
    obtain ⟨A,ha,hs,he⟩ := choice_spec hrest.1 hu'
    refine ⟨m::A,⟨List.nodup_cons.mpr ⟨fun hx => hM.1.1.not_mem_erase (hs hx),ha⟩,
      by simp,?_⟩,by rw [List.sum_cons,he]⟩
    intro x hx
    rcases List.mem_cons.mp hx with h1|h1
    · subst x; exact hM.1.2 m hm'
    · exact hrest.2 x (hs h1)
  · rintro ⟨A,ha,rfl⟩
    have hs : A.erase m ⊆ M.erase m := by
      intro x hx
      have he : x ≠ m := fun e => ha.1.not_mem_erase (e ▸ hx)
      obtain ⟨h1,h2,h3⟩ := ha.2.2 x (List.mem_of_mem_erase hx)
      exact (List.mem_erase_of_ne he).mpr (hM.2 x h1 h2 h3)
    exact List.mem_map.mpr ⟨_,choice_complete (ha.1.erase _) hs,
      (List.perm_cons_erase ha.2.1).sum_nat.symm⟩

#print axioms full_window
#print axioms fixed_minimum
/-- Minima for which the shifted upper endpoint admits one extra column. -/
def extra (q L : Nat) (M : List Nat) : List Nat :=
  M.filter (fun m => decide (q^(L+1) < 2*m))

private theorem one_row {q U L m : Nat} (hq : 1 < q) (ho : q%2 = 1)
    (hl : q^L < 2*U) (hu : 2*U ≤ q^(L+1))
    (hm : Smooth q m ∧ U ≤ m ∧ m < 2*U) :
    ∃ S : List Nat, S.Nodup ∧ S.length = (if q^(L+1) < 2*m then 2 else 1)*2^L ∧
      ∀ v, v ∈ S ↔ ∃ A, Window q m A ∧ A.sum = v := by
  by_cases he : q^(L+1) < 2*m
  · have ht : 2*m ≤ q^(L+1+1) := by
      rw [Nat.pow_succ q (L+1)]
      have := Nat.mul_le_mul_left (q^(L+1)) (show 2 ≤ q by omega)
      omega
    rw [if_pos he,← Nat.pow_succ']
    exact fixed_minimum hq ho hm.1 he ht
  · rw [if_neg he,Nat.one_mul]
    exact fixed_minimum hq ho hm.1 (by omega) (by omega)

theorem count_rows {q U L : Nat} (hq : 1 < q) (ho : q%2 = 1)
    (hl : q^L < 2*U) (hu : 2*U ≤ q^(L+1))
    {M : List Nat} (hM : Inside q U M) :
    ∃ S : List Nat, S.Nodup ∧ S.length = (M.length + (extra q L M).length)*2^L ∧
      ∀ v, v ∈ S ↔ ∃ m A, m ∈ M ∧ Window q m A ∧ A.sum = v := by
  induction M with
  | nil => exact ⟨[],by simp,by simp [extra],by simp⟩
  | cons x M ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hM.1
    have hx' := hM.2 x (by simp)
    have ht : Inside q U M := ⟨hn,fun y hy => hM.2 y (by simp [hy])⟩
    obtain ⟨S,hs,ls,es⟩ := ih ht
    obtain ⟨T,ht',lt,et⟩ := one_row hq ho hl hu hx'
    refine ⟨T++S,List.nodup_append.mpr ⟨ht',hs,?_⟩,?_,fun v => ?_⟩
    · intro a ha b hb he
      obtain ⟨A,hA,eA⟩ := (et a).mp ha
      obtain ⟨m,B,hm,hB,eB⟩ := (es b).mp hb
      have := (ht.2 m hm).2
      have := Nat.mul_le_mul_right x (show 4 ≤ q+1 by omega)
      have := Nat.mul_le_mul_right m (show 4 ≤ q+1 by omega)
      have hxm := (simultaneous hq ho (default_gap q) hA hB (by omega) (by omega)
        (eA.trans (he.trans eB.symm))).1
      exact hx (hxm ▸ hm)
    · rw [List.length_append,lt,ls,← Nat.add_mul,List.length_cons]
      unfold extra
      congr 1
      by_cases he : q^(L+1) < 2*x <;> simp [he] <;> omega
    · rw [List.mem_append,et,es]
      constructor
      · rintro (⟨A,hA,he⟩|⟨m,A,hm,hA,he⟩)
        · exact ⟨x,A,by simp,hA,he⟩
        · exact ⟨m,A,List.mem_cons_of_mem _ hm,hA,he⟩
      · rintro ⟨m,A,hm,hA,he⟩
        rcases List.mem_cons.mp hm with e|e
        · subst m; exact Or.inl ⟨A,hA,he⟩
        · exact Or.inr ⟨m,A,e,hA,he⟩

/-- Exact support size when the minimum, not the total, is restricted.
Within the band, simultaneous gives uniqueness up to permutation. -/
theorem exact_band {q U L : Nat} (hq : 1 < q) (ho : q%2 = 1)
    (hl : q^L < 2*U) (hu : 2*U ≤ q^(L+1)) :
    ∃ M S : List Nat, Full q U M ∧ M.length = L+1 ∧ S.Nodup ∧
      S.length = (L+1 + (extra q L M).length)*2^L ∧
      ∀ v, v ∈ S ↔ ∃ m A, U ≤ m ∧ m < 2*U ∧ Window q m A ∧ A.sum = v := by
  obtain ⟨M,hM,hm⟩ := full_window hq ho hl hu
  obtain ⟨S,hn,hs,he⟩ := count_rows hq ho hl hu hM.1
  refine ⟨M,S,hM,hm,hn,by rwa [hm] at hs,fun v => ?_⟩
  rw [he]
  constructor
  · rintro ⟨m,A,h,hA,e⟩
    exact ⟨m,A,(hM.1.2 m h).2.1,(hM.1.2 m h).2.2,hA,e⟩
  · rintro ⟨m,A,h1,h2,hA,e⟩
    exact ⟨m,A,hM.2 m (hA.2.2 m hA.2.1).1 h1 h2,hA,e⟩

#print axioms count_rows
#print axioms exact_band
/-! Counting by total for q = 3. Normalize the shell U ≤ m < 3U
to [4U,8U). In a normalized subset of size s, mark one of its s elements
as the normalized minimum. Two possible lifts suffice for that mark. -/

def liftTo (U x : Nat) : Nat :=
  if x < 2*U then 4*x else if x < 4*U then 2*x else x

def recover (m z : Nat) : Nat :=
  if 4*m ≤ z then z/4 else if 2*m ≤ z then z/2 else z

theorem unlift {U m x : Nat} (h : m ≤ x) (h' : x < 2*m) :
    recover m (liftTo U x) = x := by
  unfold liftTo
  split
  · unfold recover; split <;> omega
  · split <;> unfold recover <;> split <;> try split
    all_goals omega

private theorem lift_smooth {U x : Nat} (hx : Smooth 3 x) : Smooth 3 (liftTo U x) := by
  unfold liftTo
  obtain ⟨a,b,e⟩ := hx
  split
  · refine ⟨a+2,b,?_⟩
    rw [e,Nat.pow_add,Nat.mul_comm (2^a) (2^2),Nat.mul_assoc]
  · split
    · exact ⟨a+1,b,by rw [e,Nat.pow_succ',Nat.mul_assoc]⟩
    · exact ⟨a,b,e⟩

def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x::M => subsets M ++ (subsets M).map (x :: ·)

private theorem subset_size (M : List Nat) : (subsets M).length = 2^M.length := by
  induction M with
  | nil => rfl
  | cons x M ih =>
    rw [subsets,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

private theorem sub_perm {A M : List Nat} (hn : A.Nodup) (hs : A ⊆ M) :
    ∃ B ∈ subsets M, A.Perm B := by
  induction M generalizing A with
  | nil =>
    rw [List.eq_nil_of_subset_nil hs]
    exact ⟨[],by simp [subsets],.refl _⟩
  | cons x M ih =>
    by_cases h : x ∈ A
    · have hsub : A.erase x ⊆ M := by
        intro y hy
        rcases List.mem_cons.mp (hs (List.mem_of_mem_erase hy)) with e|e
        · exact False.elim (hn.not_mem_erase (e ▸ hy))
        · exact e
      obtain ⟨B,hb,hp⟩ := ih (hn.erase x) hsub
      exact ⟨x::B,List.mem_append_right _ (List.mem_map.mpr ⟨B,hb,rfl⟩),
        (List.perm_cons_erase h).trans (hp.cons _)⟩
    · have hsub : A ⊆ M := by
        intro y hy
        rcases List.mem_cons.mp (hs hy) with e|e
        · exact False.elim (h (e ▸ hy))
        · exact e
      obtain ⟨B,hb,hp⟩ := ih hn hsub
      exact ⟨B,List.mem_append_left _ hb,hp⟩

private theorem flat_bound {α β : Type} {f : α → List β} {k : Nat}
    (h : ∀ a, (f a).length ≤ k) (L : List α) : (L.flatMap f).length ≤ k*L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    have := h a
    omega

def readings (B : List Nat) (z : Nat) : List Nat :=
  [(B.map (recover (z/4))).sum, (B.map (recover (z/2))).sum]

def decode (t : Nat) (B : List Nat) : List Nat :=
  (B.take t).flatMap (readings B)

private theorem short (t : Nat) (B : List Nat) : (decode t B).length ≤ 2*t := by
  have := flat_bound (f:=readings B) (k:=2) (fun _ => Nat.le_refl _) (B.take t)
  rw [List.length_take] at this
  unfold decode
  omega

private theorem recover_sum {U t m : Nat} {A B : List Nat} (ha : Window 3 m A)
    (hm : m < 3*U) (hp : (A.map (liftTo U)).Perm B) (ht : A.length ≤ t) :
    A.sum ∈ decode t B := by
  have hlen := hp.length_eq
  rw [List.length_map] at hlen
  have he : (B.map (recover m)).sum = A.sum := by
    rw [← (hp.map (recover m)).sum_nat, List.map_map]
    have hc : A.map (recover m ∘ liftTo U) = A.map id :=
      List.map_congr_left (fun x hx => unlift (ha.2.2 x hx).2.1 (ha.2.2 x hx).2.2)
    rw [hc,List.map_id]
  have hz := hp.mem_iff.mp (List.mem_map.mpr ⟨m,ha.2.1,rfl⟩ :
    liftTo U m ∈ A.map (liftTo U))
  unfold decode
  rw [List.take_of_length_le (by omega : B.length ≤ t)]
  refine List.mem_flatMap.mpr ⟨_,hz,?_⟩
  have h : liftTo U m / 4 = m ∨ liftTo U m / 2 = m := by
    unfold liftTo; split <;> try split
    all_goals omega
  rcases h with h|h
  · unfold readings; rw [h,he]; simp
  · unfold readings; rw [h,he]; simp

#print axioms unlift
/-- A shell with minimum in [3^j,3^(j+1)). The list may overcount.
Its length is linear in the permitted number of summands t. -/
theorem shell (j t : Nat) :
    ∃ C : List Nat, C.length ≤ 8*t*2^j ∧
      ∀ m A, Window 3 m A → 3^j ≤ m → m < 3^(j+1) →
        (A.length ≤ t ∨ j+2 ≤ t) → A.sum ∈ C := by
  have hpos := Nat.one_le_pow j 3 (by decide)
  have h1 : 3^(j+1) < 2*(4*3^j) := by rw [Nat.pow_succ]; omega
  have h2 : 2*(4*3^j) ≤ 3^(j+1+1) := by rw [Nat.pow_succ,Nat.pow_succ]; omega
  obtain ⟨M,hM,hn⟩ := full_window (q:=3) (by decide) (by decide) h1 h2
  refine ⟨(subsets M).flatMap (decode t),?_,?_⟩
  · have := flat_bound (short t) (subsets M)
    rw [subset_size,hn,Nat.pow_succ,Nat.pow_succ] at this
    have he : 2*t*(2^j*2*2) = 8*t*2^j := by grind
    rwa [he] at this
  · intro m A ha hm hhi ht
    rw [Nat.pow_succ] at hhi
    have hl : (A.map (liftTo (3^j))).Nodup := by
      refine map_unique ha.1 (fun x hx y hy he => ?_)
      have := congrArg (recover m) he
      rwa [unlift (ha.2.2 x hx).2.1 (ha.2.2 x hx).2.2,
        unlift (ha.2.2 y hy).2.1 (ha.2.2 y hy).2.2] at this
    have hs : A.map (liftTo (3^j)) ⊆ M := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      obtain ⟨hsm,hlo,hup⟩ := ha.2.2 x hx
      apply hM.2 _ (lift_smooth hsm) <;> unfold liftTo <;> split <;> try split
      all_goals omega
    have hlen := hl.length_le_of_subset hs
    rw [List.length_map,hn] at hlen
    obtain ⟨B,hb,hp⟩ := sub_perm hl hs
    exact List.mem_flatMap.mpr ⟨B,hb,recover_sum ha (by omega) hp (by omega)⟩

private theorem min_sum {m : Nat} {A : List Nat} (ha : Window 3 m A) :
    m ≤ A.sum ∧ A.length*m ≤ A.sum := by
  have aux (C : List Nat) (h : ∀ x ∈ C, m ≤ x) : C.length*m ≤ C.sum := by
    induction C with
    | nil => simp
    | cons x C ih =>
      have := ih (fun y hy => h y (by simp [hy]))
      have := h x (by simp)
      rw [List.length_cons,Nat.succ_mul,List.sum_cons]
      omega
  have h := (List.perm_cons_erase ha.2.1).sum_nat
  rw [List.sum_cons] at h
  exact ⟨by omega,aux A (fun x hx => (ha.2.2 x hx).2.1)⟩

private theorem small (n : Nat) :
    ∃ C : List Nat, C.length ≤ 8*(n+1)*2^n ∧
      ∀ m A, Window 3 m A → m < 3^n → A.sum ∈ C := by
  induction n with
  | zero =>
    refine ⟨[],by simp,fun m A ha hm => ?_⟩
    have := (ha.2.2 m ha.2.1).2.2
    rw [Nat.pow_zero] at hm
    omega
  | succ n ih =>
    obtain ⟨C,hc,ec⟩ := ih
    obtain ⟨B,hb,eb⟩ := shell n (n+2)
    refine ⟨C++B,?_,fun m A ha hm => ?_⟩
    · rw [List.length_append,Nat.pow_succ]
      have h := Nat.mul_le_mul_right (2^n) (show 8*(n+1) ≤ 8*(n+2) by omega)
      rw [← Nat.mul_assoc (8*(n+1+1)),show n+1+1 = n+2 by omega]
      omega
    · by_cases h : m < 3^n
      · exact List.mem_append_left _ (ec m A ha h)
      · exact List.mem_append_right _ (eb m A ha (by omega) hm (Or.inr (by omega)))

private theorem large (b : Nat) : ∀ j : Nat,
    ∃ C : List Nat, C.length ≤ 24*b*2^j ∧
      ∀ m A, Window 3 m A → 3^j ≤ m → A.sum < (b+1)*3^j → A.sum ∈ C := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro j
    by_cases hz : b = 0
    · refine ⟨[],by simp,fun m A ha hm hx => ?_⟩
      rw [hz,Nat.zero_add,Nat.one_mul] at hx
      have := (min_sum ha).1
      omega
    obtain ⟨C,hc,ec⟩ := ih (b/3) (by omega) (j+1)
    obtain ⟨B,hb,eb⟩ := shell j b
    refine ⟨B++C,?_,fun m A ha hm hx => ?_⟩
    · rw [List.length_append]
      rw [Nat.pow_succ,← Nat.mul_assoc (24*(b/3))] at hc
      have h := Nat.mul_le_mul_right (2^j) (show 8*b + 2*(24*(b/3)) ≤ 24*b by omega)
      rw [Nat.add_mul,Nat.mul_assoc 2] at h
      omega
    · by_cases hu : m < 3^(j+1)
      · have hlt := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left A.length hm)
          (min_sum ha).2) hx
        exact List.mem_append_left _ (eb m A ha hm hu
          (Or.inl (by have := Nat.lt_of_mul_lt_mul_right hlt; omega)))
      · apply List.mem_append_right
        apply ec m A ha (by omega)
        have h := Nat.mul_le_mul_right (3^j) (show b+1 ≤ (b/3+1)*3 by omega)
        rw [Nat.pow_succ',← Nat.mul_assoc]
        exact Nat.lt_of_lt_of_le hx h

#print axioms shell
def Represented (v : Nat) : Prop := ∃ m A, Window 3 m A ∧ A.sum = v

open Classical in
noncomputable def support (X : Nat) : List Nat :=
  (List.range (X+1)).filter (fun v => decide (Represented v))

theorem support_spec {v X : Nat} :
    v ∈ support X ↔ v ≤ X ∧ Represented v := by
  simp [support,List.mem_filter,List.mem_range,Nat.lt_succ_iff]

noncomputable def count (X : Nat) : Nat := (support X).length

private theorem support_unique (X : Nat) : (support X).Nodup :=
  List.nodup_range.sublist List.filter_sublist

theorem monotone {X Y : Nat} (h : X ≤ Y) : count X ≤ count Y := by
  apply (support_unique X).length_le_of_subset
  intro v hv
  obtain ⟨h1,h2⟩ := support_spec.mp hv
  exact support_spec.mpr ⟨by omega,h2⟩

/-- Explicit finite growth along a sequence with bounded consecutive ratios. -/
def scale (J : Nat) := 4*3^J*(J+1)
def mass (J : Nat) := (J+1)*2^J

theorem lower (J : Nat) : mass J ≤ count (scale J) := by
  have := Nat.one_le_pow J 3 (by decide)
  obtain ⟨S,hn,hl,hs⟩ := many (q:=3) (U:=3^J) (L:=J)
    (by decide) (by decide) (by omega)
  have hsub : S ⊆ support (scale J) := by
    intro v hv
    obtain ⟨_,h,m,A,_,_,ha,he⟩ := hs v hv
    exact support_spec.mpr ⟨h,m,A,ha,he⟩
  unfold mass count
  rw [← hl]
  exact hn.length_le_of_subset hsub

theorem upper (J : Nat) : count (scale J) ≤ 104*mass J := by
  obtain ⟨C,hc,ec⟩ := small J
  obtain ⟨B,hb,eb⟩ := large (4*(J+1)) J
  have hsub : support (scale J) ⊆ C++B := by
    intro v hv
    obtain ⟨hx,m,A,ha,rfl⟩ := support_spec.mp hv
    by_cases h : m < 3^J
    · exact List.mem_append_left _ (ec m A ha h)
    · have e : scale J = 4*(J+1)*3^J := by unfold scale; grind
      rw [e] at hx
      have hlt := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (4*(J+1)))
        (show 0 < 3^J from Nat.pow_pos (by decide))
      exact List.mem_append_right _ (eb m A ha (by omega) (Nat.lt_of_le_of_lt hx hlt))
  have hle := (support_unique _).length_le_of_subset hsub
  rw [List.length_append] at hle
  unfold count mass
  rw [Nat.mul_assoc 8] at hc
  rw [Nat.mul_assoc 24,Nat.mul_assoc 4] at hb
  omega

theorem two_sided (J : Nat) :
    (J+1)*2^J ≤ count (4*3^J*(J+1)) ∧
    count (4*3^J*(J+1)) ≤ 104*((J+1)*2^J) :=
  ⟨lower J,upper J⟩

theorem between {X J : Nat} (h1 : scale J ≤ X) (h2 : X ≤ scale (J+1)) :
    mass J ≤ count X ∧ count X ≤ 416*mass J := by
  refine ⟨Nat.le_trans (lower J) (monotone h1),?_⟩
  have h := Nat.le_trans (monotone h2) (upper (J+1))
  have ht := Nat.mul_le_mul_right (2^J) (show (J+1+1) ≤ 2*(J+1) by omega)
  rw [Nat.mul_assoc 2] at ht
  unfold mass at *
  rw [Nat.pow_succ,← Nat.mul_assoc (J+1+1)] at h
  omega

#print axioms support_spec
#print axioms monotone
#print axioms lower
#print axioms upper
#print axioms two_sided
#print axioms between
theorem count_spec (v X : Nat) :
    v ∈ support X ↔ 0 < v ∧ v ≤ X ∧
      ∃ A : List Nat, A ≠ [] ∧ A.Nodup ∧
        (∀ x ∈ A, ∃ a b : Nat, x = 2^a*3^b) ∧
        (∀ x ∈ A, ∀ y ∈ A, x < 2*y) ∧ A.sum = v := by
  rw [support_spec]
  constructor
  · rintro ⟨hv,m,A,ha,rfl⟩
    have ht := tight_of_window ha
    have := (min_sum ha).1
    have := (ha.2.2 m ha.2.1).2.2
    exact ⟨by omega,hv,A,by intro e; have := ha.2.1; rw [e] at this; simp at this,
      ht.1,ht.2.1,ht.2.2,rfl⟩
  · rintro ⟨_,hv,A,hne,hn,hs,ht,he⟩
    have least : ∀ B : List Nat, B ≠ [] → ∃ m ∈ B, ∀ x ∈ B, m ≤ x := by
      intro B
      induction B with
      | nil => simp
      | cons b B ih =>
        intro _
        by_cases hz : B = []
        · exact ⟨b,by simp,by simp [hz]⟩
        obtain ⟨m,hm,hmin⟩ := ih hz
        by_cases hb : b ≤ m
        · refine ⟨b,by simp,fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with h|h
          · omega
          · exact Nat.le_trans hb (hmin x h)
        · refine ⟨m,by simp [hm],fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with h|h
          · omega
          · exact hmin x h
    obtain ⟨m,hm,hmin⟩ := least A hne
    exact ⟨hv,m,A,⟨hn,hm,fun x hx => ⟨hs x hx,hmin x hx,ht x hx m hm⟩⟩,he⟩

/-- All cutoffs, including the first one. The growth parameter J is
determined by X alone. -/
theorem all_cutoffs (X : Nat) (hx : 4 ≤ X) :
    ∃ J : Nat, 4*3^J*(J+1) ≤ X ∧ X < 4*3^(J+1)*(J+2) ∧
      (J+1)*2^J ≤ count X ∧ count X ≤ 416*((J+1)*2^J) := by
  have h : ∀ n : Nat, scale n ≤ X → ∃ J, scale J ≤ X ∧ X < scale (J+1) := by
    suffices ∀ d n : Nat, X-n = d → scale n ≤ X →
        ∃ J, scale J ≤ X ∧ X < scale (J+1) from fun n hn => this _ n rfl hn
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro n hd hn
      by_cases he : scale (n+1) ≤ X
      · have h1 := Nat.one_le_pow n 3 (by decide)
        have h2 := Nat.mul_le_mul_right (n+1) (show 1 ≤ 4*3^n by omega)
        rw [Nat.one_mul] at h2
        unfold scale at hn
        exact ih (X-(n+1)) (by omega) (n+1) rfl he
      · exact ⟨n,hn,by omega⟩
  obtain ⟨j,h1,h2⟩ := h 0 hx
  exact ⟨j,h1,h2,between h1 (Nat.le_of_lt h2)⟩

#print axioms count_spec
#print axioms all_cutoffs
#print axioms default_gap
#print axioms digit
#print axioms same_column
end Snug
