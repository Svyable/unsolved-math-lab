import ActualRouting

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Upper.Ledger

open Erdos845Upper
open Erdos845Upper.Weights
open Erdos845Upper.Routing

def sumBy {α : Type} (f : α→Int) : List α→Int
  | [] => 0
  | a::xs => f a+sumBy f xs

theorem sumBy_append {α : Type} (f : α→Int) (xs ys : List α) :
    sumBy f (xs++ys)=sumBy f xs+sumBy f ys := by
  induction xs with
  | nil => simp [sumBy]
  | cons a xs ih => simp only [List.cons_append,sumBy,ih]; omega

theorem sumBy_map {α β : Type} (f : β→Int) (g : α→β) (xs : List α) :
    sumBy f (xs.map g)=sumBy (fun x=>f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,sumBy,ih]

theorem sumBy_const {α : Type} (c : Int) (xs : List α) :
    sumBy (fun _ : α=>c) xs=(xs.length:Int)*c := by
  induction xs with
  | nil => simp [sumBy]
  | cons a xs ih =>
    change c+sumBy (fun _ : α=>c) xs=((xs.length:Int)+1)*c
    rw [ih,Int.add_mul,Int.one_mul]
    omega

theorem sumBy_nonneg {α : Type} (f : α→Int) (xs : List α)
    (h : ∀ x∈xs, 0≤f x) : 0≤sumBy f xs := by
  induction xs with
  | nil => simp [sumBy]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx=>h x (by simp [hx]))
    change 0≤f a+sumBy f xs
    omega

theorem sumBy_mono {α : Type} (f g : α→Int) (xs : List α)
    (h : ∀ x∈xs, f x≤g x) : sumBy f xs≤sumBy g xs := by
  induction xs with
  | nil => simp [sumBy]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun x hx=>h x (by simp [hx]))
    change f a+sumBy f xs≤g a+sumBy g xs
    omega

theorem sumBy_perm {α : Type} (f : α→Int) {xs ys : List α}
    (h : List.Perm xs ys) : sumBy f xs=sumBy f ys := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [sumBy,ih]
  | swap a b xs => simp only [sumBy]; omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

/-- Nonnegative weighted sum over a duplicate-free subcollection. -/
theorem sumBy_subset (f : Slot→Int) (xs ys : List Slot)
    (hn : xs.Nodup) (hs : xs ⊆ ys) (hf : ∀ x∈ys, 0≤f x) :
    sumBy f xs≤sumBy f ys := by
  induction xs generalizing ys with
  | nil => exact sumBy_nonneg f ys hf
  | cons a xs ih =>
    have hn' := List.nodup_cons.mp hn
    have ha : a∈ys := hs (by simp)
    have hperm := sumBy_perm f (List.perm_cons_erase ha)
    have hsub : xs ⊆ ys.erase a := by
      intro x hx
      have hne : x≠a := fun he=>hn'.1 (he ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hs (by simp [hx]))
    have htail := ih (ys.erase a) hn'.2 hsub
      (fun x hx=>hf x (List.mem_of_mem_erase hx))
    change f a+sumBy f xs≤sumBy f ys
    change sumBy f ys=f a+sumBy f (ys.erase a) at hperm
    omega

theorem nodup_map_on {α β : Type} (xs : List α) (f : α→β)
    (hn : xs.Nodup)
    (hi : ∀ a∈xs, ∀ b∈xs, f a=f b→a=b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hp := List.nodup_cons.mp hn
    simp only [List.map_cons,List.nodup_cons]
    constructor
    · intro h
      obtain ⟨b,hb,he⟩ := List.mem_map.mp h
      exact hp.1 ((hi b (by simp [hb]) a (by simp) he) ▸ hb)
    · exact ih hp.2 (fun b hb c hc he=>hi b (by simp [hb]) c (by simp [hc]) he)

/-- Each event has its actual truncated dyadic number of available charge slots. -/
def rowSlots (r u : Nat) : Nat→List Slot
  | 0 => []
  | n+1 => (List.range (delayWeight r (n+1))).map (fun d=>(u,n+1,d)) ++
      rowSlots r u n

def slots (r N : Nat) : Nat→List Slot
  | 0 => []
  | L+1 => rowSlots r L N ++ slots r N L

theorem mem_rowSlots (r u N n d : Nat) (hn : 0<n) (hN : n≤N)
    (hd : d<delayWeight r n) : (u,n,d)∈rowSlots r u N := by
  induction N with
  | zero => omega
  | succ N ih =>
    simp only [rowSlots,List.mem_append]
    by_cases he : n=N+1
    · subst n
      exact Or.inl (List.mem_map.mpr ⟨d,List.mem_range.mpr hd,rfl⟩)
    · exact Or.inr (ih (by omega))

theorem mem_slots (r N L u n d : Nat) (hu : u<L)
    (hn : 0<n) (hN : n≤N) (hd : d<delayWeight r n) :
    (u,n,d)∈slots r N L := by
  induction L with
  | zero => omega
  | succ L ih =>
    simp only [slots,List.mem_append]
    by_cases he : u=L
    · subst u
      exact Or.inl (mem_rowSlots r L N n d hn hN hd)
    · exact Or.inr (ih (by omega))

theorem slot_bounds (r u N : Nat) (q : Slot) (h : q∈rowSlots r u N) :
    q.1=u ∧ 0<q.2.1 ∧ q.2.1≤N := by
  induction N with
  | zero => simp [rowSlots] at h
  | succ N ih =>
    simp only [rowSlots,List.mem_append,List.mem_map] at h
    rcases h with ⟨d,_,he⟩|he
    · rw [← he]
      exact ⟨rfl,Nat.succ_pos N,Nat.le_refl (N+1)⟩
    · obtain ⟨h1,h2,h3⟩ := ih he
      exact ⟨h1,h2,by omega⟩

theorem slots_time (r N L : Nat) (q : Slot) (h : q∈slots r N L) : q.1<L := by
  induction L with
  | zero => simp [slots] at h
  | succ L ih =>
    simp only [slots,List.mem_append] at h
    rcases h with h|h
    · have hh := (slot_bounds r L N q h).1
      omega
    · have hh := ih h
      omega

def row (r : Nat) (a : Nat→Int) : Nat→List (Int×Int)
  | 0 => []
  | n+1 => (delayWeight r (n+1),a (n+1))::row r a n

def ledger (r N : Nat) (a : Nat→Nat→Int) : Nat→List (Int×Int)
  | 0 => []
  | L+1 => row r (a L) N ++ ledger r N a L

theorem normA_append (xs ys : List (Int×Int)) :
    normA (xs++ys)=normA xs+normA ys := by
  induction xs with
  | nil => simp [normA]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    simp only [List.cons_append,normA,ih]
    omega

theorem normB_append (xs ys : List (Int×Int)) :
    normB (xs++ys)=normB xs+normB ys := by
  induction xs with
  | nil => simp [normB]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    simp only [List.cons_append,normB,ih]
    omega

theorem dot_append (xs ys : List (Int×Int)) :
    dot (xs++ys)=dot xs+dot ys := by
  induction xs with
  | nil => simp [dot]
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    simp only [List.cons_append,dot,ih]
    omega

theorem row_normA (r N : Nat) (a : Nat→Int) :
    normA (row r a N)=(weightSum r 0 N:Int) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [row,normA,ih,weightSum,Nat.zero_mul,Nat.add_zero,Int.natCast_add,Int.natCast_mul]
    omega

theorem row_dot (r u N : Nat) (a : Nat→Nat→Int) :
    sumBy (fun q : Slot=>a q.1 q.2.1) (rowSlots r u N)=dot (row r (a u) N) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [rowSlots,sumBy_append,sumBy_map,sumBy_const,List.length_range,ih,row,dot]

theorem ledger_dot (r N L : Nat) (a : Nat→Nat→Int) :
    sumBy (fun q : Slot=>a q.1 q.2.1) (slots r N L)=dot (ledger r N a L) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [slots,ledger,sumBy_append,dot_append,row_dot,ih]

/-- Actual rectangle budget; no assumed normA bound. -/
theorem ledger_normA (r N L : Nat) (a : Nat→Nat→Int) :
    normA (ledger r N a L)≤6*(N:Int)*(L:Int) := by
  induction L with
  | zero => simp [ledger,normA]
  | succ L ih =>
    have hw : (weightSum r 0 N:Int)≤6*(N:Int) := by
      have h := actual_weight_budget r N
      omega
    simp only [ledger,normA_append,row_normA]
    change (weightSum r 0 N:Int)+normA (ledger r N a L)≤
      6*(N:Int)*((L:Int)+1)
    rw [Int.mul_add,Int.mul_one]
    omega

theorem normB_nonneg (xs : List (Int×Int)) : 0≤normB xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    have h := square_nonneg b
    change 0≤b*b+normB xs
    omega

/-- Local energy loss telescopes to a global budget on actual event heights. -/
theorem ledger_normB (r N L : Nat) (a : Nat→Nat→Int) (E : Nat→Int)
    (h : ∀ t<L, normB (row r (a t) N)≤2*(E t-E (t+1))) :
    normB (ledger r N a L)≤2*(E 0-E L) := by
  induction L with
  | zero => simp [ledger,normB]
  | succ L ih =>
    have ht := ih (fun t ht=>h t (by omega))
    have hlast := h L (by omega)
    simp only [ledger,normB_append]
    omega

/-- A source list is transported into an actual finite slot enumeration by
the scanner, with no postulated charge-count or global injectivity hypothesis. -/
theorem routed_mass (S : Schedule) (src : List Source)
    (hn : src.Nodup) (he : ∀ s∈src, Eligible S s) :
    sumBy (fun s=>S.j s.1 s.2) src≤dot (ledger S.L S.N (active S) S.L) := by
  let f : Slot→Int := fun q=>active S q.1 q.2.1
  have hmap : (src.map (route S)).Nodup :=
    nodup_map_on src (route S) hn
      (fun a ha b hb h=>route_injective S a b (he a ha) (he b hb) h)
  have hsubset : src.map (route S) ⊆ slots S.L S.N S.L := by
    intro q hq
    obtain ⟨s,hs,heq⟩ := List.mem_map.mp hq
    rw [← heq]
    have h := route_spec S s (he s hs)
    have hh := mem_slots S.L S.N S.L (route S s).1 (route S s).2.1
      (route S s).2.2 h.time_lt h.index_pos h.index_le h.delay_lt
    simpa only [Prod.eta] using hh
  have hnon : ∀ q∈slots S.L S.N S.L, 0≤f q := by
    intro q hq
    have ht := slots_time S.L S.N S.L q hq
    have hh := S.nonneg q.1 ht q.2.1
    unfold f active
    split <;> omega
  have hm := sumBy_mono (fun s : Source=>S.j s.1 s.2)
    (fun s=>f (route S s)) src (fun s hs=>(route_spec S s (he s hs)).mass_le)
  have hs := sumBy_subset f (src.map (route S)) (slots S.L S.N S.L) hmap hsubset hnon
  rw [sumBy_map] at hs
  have hd : sumBy f (slots S.L S.N S.L)=dot (ledger S.L S.N (active S) S.L) :=
    ledger_dot S.L S.N S.L (active S)
  exact Int.le_trans hm (Int.le_trans hs (by omega))

/-- Global amortized bound from local mesh/persistence/energy laws, through
the explicit scanner and actual finite slot sum. -/
theorem global_charge_bound (S : Schedule) (src : List Source) (E : Nat→Int)
    (hn : src.Nodup) (he : ∀ s∈src, Eligible S s)
    (hlocal : ∀ t<S.L, normB (row S.L (active S t) S.N)≤2*(E t-E (t+1))) :
    (sumBy (fun s=>S.j s.1 s.2) src)^2≤
      (6*(S.N:Int)*(S.L:Int))*(2*(E 0-E S.L)) := by
  have ha := routed_mass S src hn he
  have hb := ledger_normA S.L S.N S.L (active S)
  have hc := ledger_normB S.L S.N S.L (active S) E hlocal
  have hpos : 0≤sumBy (fun s=>S.j s.1 s.2) src :=
    sumBy_nonneg _ _ (fun s hs=>S.nonneg s.1 (he s hs).1 s.2)
  have hW : (0:Int)≤6*(S.N:Int)*(S.L:Int) :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.natCast_nonneg _)) (Int.natCast_nonneg _)
  have h := charge_budget (ledger S.L S.N (active S) S.L) _ _ _
    hpos ha hb hc (normB_nonneg _) hW
  simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using h

#print axioms sumBy_subset
#print axioms mem_slots
#print axioms row_normA
#print axioms ledger_dot
#print axioms ledger_normA
#print axioms ledger_normB
#print axioms routed_mass
#print axioms global_charge_bound

end Erdos845Upper.Ledger
