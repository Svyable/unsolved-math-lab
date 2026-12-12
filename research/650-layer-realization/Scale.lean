import Init

/- Exact minimum for this particular affine placement of the 17 rows.
   The common shift is unbounded, so enumeration of shifts is unnecessary. -/
namespace Scale
set_option warningAsError true
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

def coeff (i : Nat) : Nat :=
  ([16,14,14,16,8,14,6,8,8,6,2,8,0,6,2,0,0][i]?).getD 0

/-- Row i has modulus T+iP, first offset C+coeff(i)P and exactly three
    consecutive hits. The inequalities exclude the preceding and fourth
    multiples, allowing equality at an open endpoint. -/
def Fits (N T P x C : Nat) : Prop :=
  0 < P ∧ 0 < x ∧ 0 < C ∧ N = T+16*P ∧
  ∀ i ∈ List.range 17,
    C + coeff i * P ≤ T + i*P ∧
    3*N ≤ C + coeff i * P + 3*(T+i*P) ∧
    T+i*P ∣ x+C+coeff i*P

private theorem conflict {N T P x C i j g : Nat} (h : Fits N T P x C)
    (hi : i < 17) (hj : j < 17)
    (u : g ∣ T+i*P) (v : g ∣ T+j*P)
    (bad : ¬ g ∣ coeff i*P - coeff j*P) : False := by
  have h1 := Nat.dvd_trans u (h.2.2.2.2 i (List.mem_range.mpr hi)).2.2
  have h2 := Nat.dvd_trans v (h.2.2.2.2 j (List.mem_range.mpr hj)).2.2
  have hd := Nat.dvd_sub h1 h2
  rw [Nat.add_sub_add_left] at hd
  exact bad hd

def pairs : List (Nat × Nat) := [(0,5),(1,6),(2,7),(3,8),(4,9)]

private theorem five_table :
    ∀ p ∈ [1,2,3,4], ∀ r ∈ List.range 5,
    ∃ e ∈ pairs, e.1 < 17 ∧ e.2 < 17 ∧ 5 ∣ r + e.1*p ∧ 5 ∣ r + e.2*p ∧
      ¬ 5 ∣ coeff e.1*p - coeff e.2*p := by decide

private theorem liftFive (T a : Nat) (h : 5 ∣ T%5 + a) : 5 ∣ T + a := by
  have he := Nat.dvd_add h (Nat.dvd_mul_right 5 (T/5))
  rw [Nat.add_right_comm, Nat.mod_add_div] at he
  exact he

theorem spacing {N T P x C : Nat} (h : Fits N T P x C) : 5 ≤ P := by
  apply Nat.le_of_not_lt
  intro hlt
  have hp : P ∈ [1,2,3,4] := by
    have := h.1
    simp only [List.mem_cons, List.not_mem_nil]
    omega
  obtain ⟨e,_,hi,hj,u,v,bad⟩ := five_table P hp (T%5)
    (List.mem_range.mpr (Nat.mod_lt T (by decide)))
  exact conflict h hi hj (liftFive T _ u) (liftFive T _ v) bad

def blocks : List (Nat × Nat × Nat) :=
  [(0,6,30),
   (1,13,6),
   (0,11,11),
   (0,6,3),
   (1,13,3),
   (0,7,35),
   (0,6,6),
   (0,13,13),
   (1,12,11),
   (0,6,3),
   (0,5,25),
   (2,11,9),
   (0,6,6),
   (0,11,11),
   (1,8,7),
   (0,6,15),
   (1,10,9)]

private theorem height_table : ∀ r ∈ List.range 17,
    ∃ e ∈ blocks, e.1 < 17 ∧ e.2.1 < 17 ∧
      e.2.2 ∣ 240+r+e.1*5 ∧ e.2.2 ∣ 240+r+e.2.1*5 ∧
      ¬ e.2.2 ∣ coeff e.1*5 - coeff e.2.1*5 := by decide

theorem minimal {N T P x C : Nat} (h : Fits N T P x C) : 337 ≤ N := by
  have hp := spacing h
  have he := h.2.2.2.1
  have z := h.2.2.2.2 0 (by decide)
  have hz : C + 16*P ≤ T ∧ 3*N ≤ C + 16*P + 3*T := by
    have e : coeff 0 = 16 := by decide
    rw [e, Nat.zero_mul, Nat.add_zero] at z
    exact ⟨z.1,z.2.1⟩
  apply Nat.le_of_not_lt
  intro hn
  have eP : P = 5 := by omega
  subst P
  obtain ⟨e,_,hi,hj,u,v,bad⟩ := height_table (T-240) (List.mem_range.mpr (by omega))
  have ht : 240 + (T-240) = T := by omega
  rw [ht] at u v
  exact conflict h hi hj u v bad

theorem sharp : (∃ T P x C, Fits 337 T P x C) ∧
    (∀ N T P x C, Fits N T P x C → 337 ≤ N) := by
  constructor
  · refine ⟨257,5,166888945433866326962510594098244464,160,?_⟩
    unfold Fits
    decide
  · exact fun _ _ _ _ _ h => minimal h

#print axioms spacing
#print axioms minimal
#print axioms sharp
end Scale
