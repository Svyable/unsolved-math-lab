import ChargeBudget

set_option autoImplicit false
set_option warningAsError true

namespace Erdos845Upper.Trace

def factors : List Nat → Nat
  | [] => 1
  | m::ms => m*factors ms

def nextIndex (m n : Nat) : Nat := 2*(n/m)

/-- An actual inactive trajectory, not an arbitrary assignment of delays. -/
def Follow : List Nat → Nat → Nat → Prop
  | [], n, z => z=n
  | m::ms, n, z => n%m=0 ∧ Follow ms (nextIndex m n) z

def firstActive : List Nat → Nat → Option (Nat × Nat)
  | [], _ => none
  | m::ms, n =>
    if n%m=0 then
      (firstActive ms (nextIndex m n)).map (fun e => (e.1+1,e.2))
    else some (0,n)

theorem inactive_step (m n : Nat) (h : n%m=0) :
    nextIndex m n*m=2*n := by
  have hh := Nat.mod_add_div n m
  rw [h, Nat.zero_add] at hh
  unfold nextIndex
  calc
    2*(n/m)*m = 2*(m*(n/m)) := by ac_rfl
    _ = 2*n := by rw [hh]

theorem factors_odd (ms : List Nat) (h : ∀ m ∈ ms, m%2=1) :
    factors ms % 2=1 := by
  induction ms with
  | nil => decide
  | cons m ms ih =>
    have hm := h m (by simp)
    have ht := ih (fun z hz => h z (by simp [hz]))
    change (m*factors ms)%2=1
    rw [Nat.mul_mod,hm,ht] <;> decide

/-- Exact arithmetic alignment at the end of any inactive prefix. -/
theorem trace_alignment (ms : List Nat) (n z : Nat) (h : Follow ms n z) :
    z*factors ms = 2^ms.length*n := by
  induction ms generalizing n with
  | nil =>
    have hz : z=n := h
    subst z
    simp [factors]
  | cons m ms ih =>
    have ht : Follow ms (nextIndex m n) z := h.2
    have hi := ih (nextIndex m n) ht
    have he := inactive_step m n h.1
    calc
      z*factors (m::ms) = (z*factors ms)*m := by
        change z*(m*factors ms) = _
        ac_rfl
      _ = (2^ms.length*nextIndex m n)*m := by rw [hi]
      _ = 2^ms.length*(nextIndex m n*m) := by rw [Nat.mul_assoc]
      _ = 2^ms.length*(2*n) := by rw [he]
      _ = 2^(m::ms).length*n := by
        simp only [List.length_cons, Nat.pow_succ, Nat.mul_assoc]

theorem trace_positive (ms : List Nat) (n z : Nat) (hn : 0<n)
    (ht : Follow ms n z) : 0<z := by
  have he := trace_alignment ms n z ht
  have hh : 0<2^ms.length*n := Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) hn
  by_cases hz : z=0
  · rw [hz,Nat.zero_mul] at he
    omega
  · omega

theorem trace_divisor (ms : List Nat) (n z : Nat) (ht : Follow ms n z)
    (ho : ∀ m ∈ ms, m%2=1) : ∃ v : Nat, z=2^ms.length*v :=
  Erdos845Upper.odd_multiplier_delay ms.length z (factors ms) n
    (factors_odd ms ho) (trace_alignment ms n z ht)

/-- The actual inactive trace preserves a physical point when all mesh widths
are represented in common integer units. -/
theorem physical_invariant (ms : List Nat) (n z w v : Nat)
    (ht : Follow ms n z) (hm : 2^ms.length*v=factors ms*w) :
    z*v=n*w := by
  have he := trace_alignment ms n z ht
  have hc : 2^ms.length*(z*v)=2^ms.length*(n*w) := by
    calc
      _ = z*(2^ms.length*v) := by ac_rfl
      _ = z*(factors ms*w) := by rw [hm]
      _ = (z*factors ms)*w := by rw [Nat.mul_assoc]
      _ = (2^ms.length*n)*w := by rw [he]
      _ = _ := by rw [Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<2)) hc

theorem spatial_bound (ms : List Nat) (n z w v D N : Nat)
    (ht : Follow ms n z) (hm : 2^ms.length*v=factors ms*w)
    (hD : 0<D) (hv : D≤v) (hx : n*w≤N*D) : z≤N := by
  have he := physical_invariant ms n z w v ht hm
  have hh : z*D≤N*D := by
    calc
      z*D ≤ z*v := Nat.mul_le_mul_left z hv
      _ = n*w := he
      _ ≤ N*D := hx
  by_cases h : z≤N
  · exact h
  · have hlt : N<z := by omega
    have hm' := Nat.mul_lt_mul_of_pos_right hlt hD
    omega

/-- The scanner finds the first active boundary or certifies a complete
inactive trace. The prefix length and actual current index are returned. -/
theorem firstActive_spec (ms : List Nat) (n : Nat) :
    (firstActive ms n=none ∧ ∃ z, Follow ms n z) ∨
    (∃ pre : List Nat, ∃ m : Nat, ∃ rest : List Nat, ∃ z : Nat,
      ms=pre++m::rest ∧ Follow pre n z ∧ z%m≠0 ∧
      firstActive ms n=some (pre.length,z)) := by
  induction ms generalizing n with
  | nil => exact Or.inl ⟨rfl,n,rfl⟩
  | cons m ms ih =>
    by_cases h : n%m=0
    · rcases ih (nextIndex m n) with hnone|hactive
      · obtain ⟨he,z,hz⟩ := hnone
        apply Or.inl
        refine ⟨?_,z,⟨h,hz⟩⟩
        simp only [firstActive,if_pos h,he,Option.map_none]
      · obtain ⟨pre,k,rest,z,he,hz,hmod,hscan⟩ := hactive
        apply Or.inr
        refine ⟨m::pre,k,rest,z,?_,⟨h,hz⟩,hmod,?_⟩
        · exact congrArg (List.cons m) he
        · simp only [firstActive,if_pos h,hscan,Option.map_some,List.length_cons]
    · exact Or.inr ⟨[],m,ms,n,rfl,rfl,h,by simp [firstActive,h]⟩

/-- A bounded positive boundary cannot remain inactive beyond the dyadic deadline.
The bound is only on its actual complete trace, if that trace exists. -/
theorem first_active_deadline (ms : List Nat) (n N : Nat) (hn : 0<n)
    (ho : ∀ m ∈ ms, m%2=1)
    (hb : ∀ z, Follow ms n z → z≤N) (hN : N<2^ms.length) :
    ∃ pre : List Nat, ∃ m : Nat, ∃ rest : List Nat, ∃ z : Nat,
      ms=pre++m::rest ∧ Follow pre n z ∧ z%m≠0 ∧
      firstActive ms n=some (pre.length,z) := by
  rcases firstActive_spec ms n with hnone|hactive
  · obtain ⟨_,z,hz⟩ := hnone
    have hpos := trace_positive ms n z hn hz
    have hd := Erdos845Upper.delay_deadline ms.length z (factors ms) n N
      (factors_odd ms ho) (trace_alignment ms n z hz) hpos (hb z hz)
    omega
  · exact hactive

/-- The terminal mesh alone discharges the deadline premise: no assumed
existence of a charging map or a bound on every intermediate delay. -/
theorem first_active_physical (ms : List Nat) (n w v D N : Nat)
    (hn : 0<n) (ho : ∀ m ∈ ms, m%2=1)
    (hm : 2^ms.length*v=factors ms*w) (hD : 0<D)
    (hv : D≤v) (hx : n*w≤N*D) (hN : N<2^ms.length) :
    ∃ pre : List Nat, ∃ m : Nat, ∃ rest : List Nat, ∃ z : Nat,
      ms=pre++m::rest ∧ Follow pre n z ∧ z%m≠0 ∧
      firstActive ms n=some (pre.length,z) := by
  exact first_active_deadline ms n N hn ho
    (fun z hz => spatial_bound ms n z w v D N hz hm hD hv hx) hN

theorem first_active_fixture : firstActive [1,1,3] 1=some (2,4) := by decide

theorem even_trace_falsifier :
    firstActive [2,2,2] 2=none ∧ 2<2^([2,2,2] : List Nat).length := by decide

#print axioms inactive_step
#print axioms trace_alignment
#print axioms trace_divisor
#print axioms physical_invariant
#print axioms spatial_bound
#print axioms firstActive_spec
#print axioms first_active_deadline
#print axioms first_active_physical
#print axioms first_active_fixture
#print axioms even_trace_falsifier

end Erdos845Upper.Trace
