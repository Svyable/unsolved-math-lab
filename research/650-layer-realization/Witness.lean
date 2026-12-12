import Init

/- An open interval of length 3N with 17 distinct moduli and matching
   number exactly 16. All points are integers. No external dependencies. -/
namespace Seventeen
set_option warningAsError true
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def origin : Nat := 166888945433866326962510594098244464
def moduli : List Nat := [257,262,267,272,277,282,287,292,297,302,307,312,317,322,327,332,337]
def offsets : List Nat := [160,170,190,200,230,240,477,492,497,512,754,764,784,794,824,834]
def chosen : List (Nat × Nat) :=
  [(257,origin+240),
   (282,origin+230),
   (262,origin+492),
   (327,origin+497),
   (297,origin+200),
   (272,origin+512),
   (287,origin+190),
   (317,origin+477),
   (267,origin+764),
   (292,origin+784),
   (307,origin+170),
   (302,origin+794),
   (332,origin+160),
   (277,origin+754),
   (312,origin+824),
   (322,origin+834)]

/-- All pairs are actual divisibilities. Both projections are injective
    on the list. This also rules out repeating an edge. -/
def Matching (x N : Nat) (A : List Nat) (E : List (Nat × Nat)) : Prop :=
  (E.map Prod.fst).Nodup ∧ (E.map Prod.snd).Nodup ∧
  ∀ e ∈ E, e.1 ∈ A ∧ x < e.2 ∧ e.2 < x + 3*N ∧ e.1 ∣ e.2

/-- Checking the previous and the next hit makes this certificate exhaustive
    even when the first excluded multiple lies exactly on the right endpoint. -/
theorem window {x c d k N : Nat} (hc : 0 < c) (hcd : c ≤ d)
    (hd : d ≤ N) (hinside : c < N) (hdiv : d ∣ x+c) (hstop : k*N ≤ c + k*d) (z : Nat) :
    (x < z ∧ z < x + k*N ∧ d ∣ z) ↔ ∃ j < k, z = x+c + j*d := by
  constructor
  · rintro ⟨hlo,hhi,hz⟩
    have hx : x+c ≤ z := by
      apply Nat.le_of_not_lt
      intro h
      have hp := Nat.le_of_dvd (show 0 < x+c-z by omega) (Nat.dvd_sub hdiv hz)
      omega
    obtain ⟨j,hj⟩ := Nat.dvd_sub hz hdiv
    rw [Nat.mul_comm d j] at hj
    have hjk : j < k := by
      apply Nat.lt_of_not_ge
      intro h
      have := Nat.mul_le_mul_right d h
      omega
    exact ⟨j,hjk,by omega⟩
  · rintro ⟨j,hj,rfl⟩
    have he' := Nat.mul_le_mul (show j ≤ k-1 by omega) hd
    have hsplit : k*N = (k-1)*N + N := by
      conv => lhs; rw [show k = k-1+1 by omega, Nat.succ_mul]
    exact ⟨by omega, by omega, Nat.dvd_add hdiv (Nat.dvd_mul_left _ _)⟩

theorem valid : 0 < origin ∧ moduli.Nodup ∧ moduli.length = 17 ∧
    ∀ d ∈ moduli, 0 < d ∧ d ≤ 337 := by decide

theorem certificate : ∀ d ∈ moduli, ∃ c ∈ offsets,
    0 < c ∧ c ≤ d ∧ d ≤ 337 ∧ c < 337 ∧ d ∣ origin + c ∧ 3*337 ≤ c + 3*d ∧
    c+d ∈ offsets ∧ c+2*d ∈ offsets := by decide

theorem cover {d z : Nat} (h : d ∈ moduli)
    (hz : origin < z ∧ z < origin + 3*337 ∧ d ∣ z) :
    z ∈ offsets.map (fun u => origin + u) := by
  obtain ⟨c,hm,hc,hcd,hd,hinside,hdiv,hs,h1,h2⟩ := certificate d h
  obtain ⟨j,hj,he⟩ := (window hc hcd hd hinside hdiv hs z).mp hz
  apply List.mem_map.mpr
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj' with rfl | rfl | rfl
  · exact ⟨c,hm,by simp only [Nat.zero_mul] at he; omega⟩
  · exact ⟨c+d,h1,by simp only [Nat.one_mul] at he; omega⟩
  · exact ⟨c+2*d,h2,by omega⟩

theorem upper (E : List (Nat × Nat)) (h : Matching origin 337 moduli E) :
    E.length ≤ 16 := by
  have hsub : E.map Prod.snd ⊆ offsets.map (fun u => origin + u) := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    exact cover (h.2.2 e he).1 (h.2.2 e he).2
  have he := List.Nodup.length_le_of_subset h.2.1 hsub
  rw [List.length_map, List.length_map] at he
  exact he

theorem lower : Matching origin 337 moduli chosen ∧ chosen.length = 16 := by
  unfold Matching
  decide

/-- A single exact instance, giving the upper bound f₃(17) ≤ 16.
    This does not assert a universal matching lower bound. -/
theorem seventeen :
    ∃ (x N : Nat) (A : List Nat), 0 < x ∧ A.Nodup ∧ A.length = 17 ∧
      (∀ d ∈ A, 0 < d ∧ d ≤ N) ∧
      (∃ E, Matching x N A E ∧ E.length = 16) ∧
      (∀ E, Matching x N A E → E.length ≤ 16) :=
  ⟨origin,337,moduli,valid.1,valid.2.1,valid.2.2.1,valid.2.2.2,
    ⟨chosen,lower⟩,upper⟩

/-- If c = d = N = 1, the third predicted hit is the open endpoint. -/
theorem endpoint_control :
    1 ∣ 1+1 ∧ 3*1 ≤ 1+3*1 ∧ 4 = 1+1+2*1 ∧ ¬ (4 < 1+3*1) := by decide

#print axioms endpoint_control
#print axioms window
#print axioms valid
#print axioms certificate
#print axioms cover
#print axioms lower
#print axioms upper
#print axioms seventeen
end Seventeen
