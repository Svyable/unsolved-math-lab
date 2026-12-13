import TraceCharge
import DelayWeights

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Upper.Routing

open Erdos845Upper.Trace
open Erdos845Upper.Weights

abbrev Source := Nat × Nat
abbrev Slot := Nat × Nat × Nat

/-- Local laws in common integer units. No global routing or energy certificate. -/
structure Schedule where
  L : Nat
  N : Nat
  D : Nat
  m : Nat → Nat
  w : Nat → Nat
  j : Nat → Nat → Int
  positiveD : 0<D
  odd : ∀ t<L, m t%2=1
  mesh : ∀ t<L, 2*w (t+1)=m t*w t
  lower : ∀ t≤L, D≤w t
  nonneg : ∀ t<L, ∀ n, 0≤j t n
  persist : ∀ t<L, ∀ n, n%m t=0 → j t n≤j (t+1) (nextIndex (m t) n)

def segment (m : Nat → Nat) (t : Nat) : Nat → List Nat
  | 0 => []
  | r+1 => m t :: segment m (t+1) r

theorem segment_length (m : Nat→Nat) (t r : Nat) :
    (segment m t r).length=r := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih => simp only [segment,List.length_cons,ih]

theorem segment_mem (m : Nat→Nat) (t r a : Nat)
    (h : a∈segment m t r) :
    ∃ u : Nat, t≤u ∧ u<t+r ∧ a=m u := by
  induction r generalizing t with
  | zero => simp [segment] at h
  | succ r ih =>
    simp only [segment,List.mem_cons] at h
    rcases h with he|he
    · exact ⟨t,by omega,by omega,he⟩
    · obtain ⟨u,h1,h2,h3⟩ := ih (t+1) he
      exact ⟨u,by omega,by omega,h3⟩

theorem prefix_length (m : Nat→Nat) (t r : Nat) (pre rest : List Nat)
    (h : segment m t r=pre++rest) : pre.length+rest.length=r := by
  have hh := congrArg List.length h
  simpa only [segment_length,List.length_append] using hh.symm

/-- Actual mesh transport for a prefix of the concrete time segment. -/
theorem prefix_mesh (S : Schedule) (t r : Nat) (pre rest : List Nat)
    (h : segment S.m t r=pre++rest) (hb : t+r≤S.L) :
    2^pre.length*S.w (t+pre.length)=factors pre*S.w t := by
  induction pre generalizing t r with
  | nil => simp [factors]
  | cons a pre ih =>
    cases r with
    | zero => simp [segment] at h
    | succ r =>
      have he : S.m t::segment S.m (t+1) r=a::(pre++rest) := h
      obtain ⟨ha,ht⟩ := List.cons.inj he
      have hn := ih (t+1) r ht (by omega)
      have hm := S.mesh t (by omega)
      have hh : t+(pre.length+1)=(t+1)+pre.length := by omega
      simp only [List.length_cons,factors,Nat.pow_succ]
      rw [hh]
      calc
        _ = 2*(2^pre.length*S.w ((t+1)+pre.length)) := by ac_rfl
        _ = 2*(factors pre*S.w (t+1)) := by rw [hn]
        _ = factors pre*(2*S.w (t+1)) := by ac_rfl
        _ = factors pre*(S.m t*S.w t) := by rw [hm]
        _ = _ := by rw [ha]; ac_rfl

theorem prefix_odd (S : Schedule) (t r : Nat) (pre rest : List Nat)
    (h : segment S.m t r=pre++rest) (hb : t+r≤S.L) :
    ∀ a∈pre, a%2=1 := by
  intro a ha
  have hh : a∈segment S.m t r := by
    rw [h]
    exact List.mem_append.mpr (Or.inl ha)
  obtain ⟨u,_,hu,he⟩ := segment_mem S.m t r a hh
  rw [he]
  exact S.odd u (by omega)

theorem prefix_next (m : Nat→Nat) (t r : Nat) (pre rest : List Nat) (a : Nat)
    (h : segment m t r=pre++a::rest) : a=m (t+pre.length) := by
  induction pre generalizing t r with
  | nil =>
    cases r with
    | zero => simp [segment] at h
    | succ r =>
      have he : m t::segment m (t+1) r=a::rest := h
      simpa only [List.length_nil,Nat.add_zero] using (List.cons.inj he).1.symm
  | cons b pre ih =>
    cases r with
    | zero => simp [segment] at h
    | succ r =>
      have he : m t::segment m (t+1) r=b::(pre++a::rest) := h
      have hi := ih (t+1) r (List.cons.inj he).2
      have hh : t+(pre.length+1)=(t+1)+pre.length := by omega
      simpa only [List.length_cons,hh] using hi

/-- The local persistence law iterates on the very same inactive trajectory. -/
theorem prefix_persist (S : Schedule) (t r n z : Nat) (pre rest : List Nat)
    (h : segment S.m t r=pre++rest) (hb : t+r≤S.L)
    (hf : Follow pre n z) : S.j t n≤S.j (t+pre.length) z := by
  induction pre generalizing t r n with
  | nil =>
    have he : z=n := hf
    subst z
    simp
  | cons a pre ih =>
    cases r with
    | zero => simp [segment] at h
    | succ r =>
      have he : S.m t::segment S.m (t+1) r=a::(pre++rest) := h
      obtain ⟨ha,ht⟩ := List.cons.inj he
      have hf1 : n%a=0 := hf.1
      have hf2 : Follow pre (nextIndex a n) z := hf.2
      have hp := S.persist t (by omega) n (by rwa [ha])
      rw [ha] at hp
      have hi := ih (t+1) r (nextIndex a n) ht (by omega) hf2
      have hh : t+(pre.length+1)=(t+1)+pre.length := by omega
      simp only [List.length_cons,hh]
      exact Int.le_trans hp hi

def Eligible (S : Schedule) (s : Source) : Prop :=
  s.1<S.L ∧ 0<s.2 ∧ s.2*S.w s.1≤S.N*S.D ∧ S.N<2^(S.L-s.1)

def active (S : Schedule) (t n : Nat) : Int :=
  if n%S.m t=0 then 0 else S.j t n

def route (S : Schedule) (s : Source) : Slot :=
  match firstActive (segment S.m s.1 (S.L-s.1)) s.2 with
  | some (d,n) => (s.1+d,n,d)
  | none => (0,0,0)

structure Routed (S : Schedule) (s : Source) (q : Slot) : Prop where
  time_lt : q.1<S.L
  index_pos : 0<q.2.1
  index_le : q.2.1≤S.N
  delay_lt : q.2.2<delayWeight S.L q.2.1
  time_eq : q.1=s.1+q.2.2
  physical : q.2.1*S.w q.1=s.2*S.w s.1
  mass_le : S.j s.1 s.2≤active S q.1 q.2.1

/-- Discharge all routing properties from the executable first-active scanner. -/
theorem route_spec (S : Schedule) (s : Source) (h : Eligible S s) :
    Routed S s (route S s) := by
  obtain ⟨ht,hn,hx,hdeadline⟩ := h
  let r := S.L-s.1
  have hb : s.1+r=S.L := by dsimp [r]; omega
  have ho : ∀ a∈segment S.m s.1 r, a%2=1 := by
    intro a ha
    obtain ⟨u,_,hu,he⟩ := segment_mem S.m s.1 r a ha
    rw [he]
    exact S.odd u (by omega)
  have hfull : 2^r*S.w S.L=factors (segment S.m s.1 r)*S.w s.1 := by
    have hh := prefix_mesh S s.1 r (segment S.m s.1 r) [] (by simp) (by omega)
    simpa only [segment_length,hb] using hh
  have hmesh : 2^(segment S.m s.1 r).length*S.w S.L=
      factors (segment S.m s.1 r)*S.w s.1 := by
    simpa only [segment_length] using hfull
  have hpow : S.N<2^(segment S.m s.1 r).length := by
    simpa only [segment_length] using hdeadline
  obtain ⟨pre,a,rest,z,he,htrace,hmod,hscan⟩ :=
    first_active_physical (segment S.m s.1 r) s.2 (S.w s.1) (S.w S.L)
      S.D S.N hn ho hmesh S.positiveD (S.lower S.L (by omega)) hx hpow
  have hlen := prefix_length S.m s.1 r pre (a::rest) he
  have htime : s.1+pre.length<S.L := by
    simp only [List.length_cons] at hlen
    omega
  have hpm := prefix_mesh S s.1 r pre (a::rest) he (by omega)
  have hpos := trace_positive pre s.2 z hn htrace
  have hbound := spatial_bound pre s.2 z (S.w s.1) (S.w (s.1+pre.length))
    S.D S.N htrace hpm S.positiveD (S.lower _ (by omega)) hx
  have hphys := physical_invariant pre s.2 z (S.w s.1) (S.w (s.1+pre.length))
    htrace hpm
  obtain ⟨v,hv⟩ := trace_divisor pre s.2 z htrace
    (prefix_odd S s.1 r pre (a::rest) he (by omega))
  have hd := divisor_weight pre.length S.L z v (by omega) hv
  have hp := prefix_persist S s.1 r s.2 z pre (a::rest) he (by omega) htrace
  have hnext := prefix_next S.m s.1 r pre rest a he
  rw [hnext] at hmod
  unfold route
  change Routed S s (match firstActive (segment S.m s.1 r) s.2 with
    | some (d,n) => (s.1+d,n,d)
    | none => (0,0,0))
  rw [hscan]
  refine ⟨htime,hpos,hbound,Nat.lt_of_succ_le hd,rfl,hphys,?_⟩
  change S.j s.1 s.2≤active S (s.1+pre.length) z
  simpa only [active,if_neg hmod] using hp

/-- Physical location and elapsed time determine the source uniquely. -/
theorem route_injective (S : Schedule) (a b : Source)
    (ha : Eligible S a) (hb : Eligible S b) (he : route S a=route S b) :
    a=b := by
  have ra := route_spec S a ha
  have rb := route_spec S b hb
  rw [← he] at rb
  have hta := ra.time_eq
  have htb := rb.time_eq
  have ht : a.1=b.1 := by omega
  have hpa := ra.physical
  have hpb := rb.physical
  rw [← ht] at hpb
  have hh : a.2*S.w a.1=b.2*S.w a.1 := by omega
  have hpos : 0<S.w a.1 := by
    have hlow := S.lower a.1 (by have h := ha.1; omega)
    have hD := S.positiveD
    omega
  have hc : S.w a.1*a.2=S.w a.1*b.2 := by
    simpa only [Nat.mul_comm (S.w a.1)] using hh
  exact Prod.ext ht (Nat.eq_of_mul_eq_mul_left hpos hc)

#print axioms prefix_mesh
#print axioms prefix_odd
#print axioms prefix_next
#print axioms prefix_persist
#print axioms route_spec
#print axioms route_injective

end Erdos845Upper.Routing
