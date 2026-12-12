import Lean
set_option autoImplicit false
set_option warningAsError true
namespace Erdos845Critical

/-- Enumerates all subset sums, with one occurrence for each subset. -/
def subsetSums : List Int → List Int
  | [] => [0]
  | w :: ws => subsetSums ws ++ (subsetSums ws).map (w + ·)

def total (ws : List Int) : Int := ws.foldr (· + ·) 0

def energy (ws : List Int) : Int := total (ws.map fun w => w*w)

def moment (ws : List Int) : Int :=
  total ((subsetSums ws).map fun s => (2*s-total ws)*(2*s-total ws))

@[simp] theorem total_nil : total [] = 0 := rfl
@[simp] theorem total_cons (w : Int) (ws : List Int) : total (w::ws) = w+total ws := rfl

theorem total_append (xs ys : List Int) : total (xs++ys)=total xs+total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [List.cons_append, total_cons, ih]
    omega

theorem total_nonneg (ws : List Int) (h : ∀ w ∈ ws, 0≤w) : 0≤total ws := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw := h w (by simp)
    have hws := ih (fun x hx => h x (by simp [hx]))
    simp only [total_cons]
    omega

theorem subsetSums_length (ws : List Int) : (subsetSums ws).length = 2^ws.length := by
  induction ws with
  | nil => simp [subsetSums]
  | cons w ws ih =>
    simp only [subsetSums, List.length_append, List.length_map, List.length_cons, ih, Nat.pow_succ]
    omega

theorem subsetSums_length_pos (ws : List Int) : 0 < (subsetSums ws).length := by
  induction ws with
  | nil => simp [subsetSums]
  | cons w ws ih =>
    simp only [subsetSums, List.length_append, List.length_map]
    omega

theorem paired_squares (xs : List Int) (a c : Int) :
    total (xs.map fun s => (2*s-(a+c))*(2*s-(a+c))) +
      total (xs.map fun s => (2*(a+s)-(a+c))*(2*(a+s)-(a+c))) =
      2*total (xs.map fun s => (2*s-c)*(2*s-c)) + 2*(xs.length:Int)*a*a := by
  induction xs with
  | nil => simp [total]
  | cons s xs ih =>
    simp only [List.map_cons, total_cons, List.length_cons, Int.natCast_add, Int.natCast_one]
    grind only

theorem moment_cons (w : Int) (ws : List Int) :
    moment (w::ws) = 2*moment ws + 2*((subsetSums ws).length:Int)*w*w := by
  simp only [moment, subsetSums, total_cons, List.map_append, total_append, List.map_map]
  exact paired_squares (subsetSums ws) w (total ws)

/-- Exact second central moment, multiplied by four and by the number of subsets. -/
theorem centered_second_moment (ws : List Int) :
    moment ws = ((subsetSums ws).length:Int)*energy ws := by
  induction ws with
  | nil => simp [moment, subsetSums, energy, total]
  | cons w ws ih =>
    rw [moment_cons, ih]
    simp only [subsetSums, List.length_append, List.length_map, Int.natCast_add,
      energy, List.map_cons, total_cons]
    grind only

/-- Low-threshold mass bound for a finite list of nonnegative integers. -/
theorem mass_filter_bound (xs : List Int) (h : Int)
    (hn : ∀ x ∈ xs, 0 ≤ x) :
    (xs.length:Int)*h ≤
      ((xs.filter fun x => decide (x ≤ h)).length:Int)*h + total xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hxnon := hn x (by simp)
    have hi := ih (fun z hz => hn z (by simp [hz]))
    by_cases hx : x ≤ h
    · simp [List.filter, hx, Int.add_mul, total_cons]
      omega
    · simp [List.filter, hx, Int.add_mul, total_cons]
      omega

/-- At least three quarters of a nonnegative sample lie below the stated threshold. -/
theorem three_quarters_small (xs : List Int) (h : Int) (hh : 0 < h)
    (hn : ∀ x ∈ xs, 0 ≤ x)
    (hm : 4*total xs ≤ (xs.length:Int)*h) :
    3*xs.length ≤ 4*(xs.filter fun x => decide (x ≤ h)).length := by
  have hmass := mass_filter_bound xs h hn
  have hfour := Int.mul_le_mul_of_nonneg_left hmass (by decide : (0:Int) ≤ 4)
  have hcross : (3*(xs.length:Int))*h ≤
      (4*((xs.filter fun x => decide (x ≤ h)).length:Int))*h := by
    grind only
  by_cases hout : 3*xs.length ≤ 4*(xs.filter fun x => decide (x ≤ h)).length
  · exact hout
  · have hstrict : (4*((xs.filter fun x => decide (x ≤ h)).length:Int)) <
        3*(xs.length:Int) := by omega
    have hmul := Int.mul_lt_mul_of_pos_right hstrict hh
    omega

theorem int_square_nonneg (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- h bounds the square of twice the central deviation. -/
def centralGood (ws : List Int) (h : Int) : List Int :=
  (subsetSums ws).filter fun s =>
    decide ((2*s-total ws)*(2*s-total ws) ≤ h)

/-- Exact finite Chebyshev bound, with no measure or independence hypotheses. -/
theorem subset_sum_three_quarters (ws : List Int) (h : Int)
    (hh : 0 < h) (he : 4*energy ws ≤ h) :
    3*2^ws.length ≤ 4*(centralGood ws h).length := by
  let es := (subsetSums ws).map fun s => (2*s-total ws)*(2*s-total ws)
  have hpos : ∀ e ∈ es, 0 ≤ e := by
    intro e he
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp he
    exact int_square_nonneg _
  have hm : 4*total es ≤ (es.length:Int)*h := by
    have hl : 0 ≤ ((subsetSums ws).length:Int) := by omega
    have hd := Int.mul_le_mul_of_nonneg_left he hl
    have hmoment := centered_second_moment ws
    dsimp [es]
    simp only [List.length_map]
    unfold moment at hmoment
    grind only
  have hgood := three_quarters_small es h hh hpos hm
  simp only [es, List.length_map, List.filter_map, List.length_map] at hgood
  change 3*(subsetSums ws).length ≤ 4*(centralGood ws h).length at hgood
  simpa only [subsetSums_length] using hgood

#print axioms mass_filter_bound
#print axioms subset_sum_three_quarters

#print axioms subsetSums_length
#print axioms centered_second_moment

theorem subsetSums_nonneg (ws : List Int)
    (h : ∀ w ∈ ws, 0 ≤ w) : ∀ s ∈ subsetSums ws, 0 ≤ s := by
  induction ws with
  | nil => simp [subsetSums]
  | cons w ws ih =>
    have hw := h w (by simp)
    have ht : ∀ v ∈ ws, 0 ≤ v := fun v hv => h v (by simp [hv])
    intro s hs
    simp only [subsetSums, List.mem_append, List.mem_map] at hs
    cases hs with
    | inl hs => exact ih ht s hs
    | inr hs =>
      obtain ⟨x, hx, rfl⟩ := hs
      have hn := ih ht x hx
      omega

/-- A positive-weight subset-sum enumeration contains zero exactly once. -/
theorem subsetSums_zero_filter (ws : List Int)
    (h : ∀ w ∈ ws, 0 < w) :
    (subsetSums ws).filter (fun s => decide (s = 0)) = [0] := by
  induction ws with
  | nil => simp [subsetSums]
  | cons w ws ih =>
    have hw := h w (by simp)
    have ht : ∀ v ∈ ws, 0 < v := fun v hv => h v (by simp [hv])
    have hz : ((subsetSums ws).map (w + ·)).filter
        (fun s => decide (s = 0)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro s hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
      have hn := subsetSums_nonneg ws (fun v hv => by have := ht v hv; omega) x hx
      simp only [decide_eq_true_eq]
      omega
    simp only [subsetSums, List.filter_append, ih ht, hz, List.append_nil]

theorem positive_zero_partition (xs : List Int)
    (hn : ∀ x ∈ xs, 0 ≤ x) :
    xs.length = (xs.filter fun x => decide (0 < x)).length +
      (xs.filter fun x => decide (x = 0)).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hn x (by simp)
    have ht := ih (fun y hy => hn y (by simp [hy]))
    by_cases hz : x = 0
    · subst x
      simp [List.filter]
      omega
    · have hp : 0 < x := by omega
      simp [List.filter, hz, hp]
      omega

def positiveGood (ws : List Int) (h : Int) : List Int :=
  (centralGood ws h).filter fun s => decide (0 < s)

theorem centralGood_drop_zero (ws : List Int) (h : Int)
    (hpos : ∀ w ∈ ws, 0 < w) :
    (centralGood ws h).length ≤ (positiveGood ws h).length + 1 := by
  have hn : ∀ s ∈ centralGood ws h, 0 ≤ s := by
    intro s hs
    exact subsetSums_nonneg ws (fun w hw => by have := hpos w hw; omega)
      s (List.mem_filter.mp hs).1
  have hp := positive_zero_partition (centralGood ws h) hn
  have hcomm : ((centralGood ws h).filter fun s => decide (s = 0)) =
      ((subsetSums ws).filter fun s => decide (s = 0)).filter
        (fun s => decide ((2*s-total ws)*(2*s-total ws) ≤ h)) := by
    simp only [centralGood, List.filter_filter, Bool.and_comm]
  have hz : ((centralGood ws h).filter fun s => decide (s = 0)).length ≤ 1 := by
    rw [hcomm, subsetSums_zero_filter ws hpos]
    exact List.length_filter_le _ [0]
  change (centralGood ws h).length ≤
    ((centralGood ws h).filter fun s => decide (0 < s)).length + 1
  omega

/-- At least half of all subsets give positive sums in the concentration band. -/
theorem positive_concentrated_half (ws : List Int) (h : Int)
    (hpos : ∀ w ∈ ws, 0 < w) (hlen : 2 ≤ ws.length)
    (hh : 0 < h) (he : 4*energy ws ≤ h) :
    2^ws.length ≤ 2*(positiveGood ws h).length := by
  have hgood := subset_sum_three_quarters ws h hh he
  have hdrop := centralGood_drop_zero ws h hpos
  have hfour : 4 ≤ 2^ws.length := by
    cases ws with
    | nil => simp at hlen
    | cons a ws =>
      cases ws with
      | nil => simp at hlen
      | cons b ws =>
        have hp := subsetSums_length_pos ws
        have hl := subsetSums_length ws
        simp only [List.length_cons, Nat.pow_succ]
        omega
  omega

/-- Uniform positive weight bounds give the required energy estimate. -/
theorem energy_le_uniform (ws : List Int) (B : Int)
    (h : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ B) :
    energy ws ≤ (ws.length:Int)*B*B := by
  induction ws with
  | nil => simp [energy, total]
  | cons w ws ih =>
    have hw := h w (by simp)
    have ht := ih (fun v hv => h v (by simp [hv]))
    have hs := Int.mul_self_le_mul_self hw.1 hw.2
    change w*w + energy ws ≤ ((ws.length:Int)+1)*B*B
    simp only [Int.add_mul, Int.one_mul]
    omega

theorem int_square_bounds (z R : Int) (hR : 0 ≤ R) (hs : z*z ≤ R*R) :
    -R ≤ z ∧ z ≤ R := by
  constructor
  · by_cases hz : -R ≤ z
    · exact hz
    · have hn : R < -z := by omega
      have hsq := Int.mul_self_lt_mul_self hR hn
      rw [Int.neg_mul_neg] at hsq
      omega
  · by_cases hz : z ≤ R
    · exact hz
    · have hn : R < z := by omega
      have hsq := Int.mul_self_lt_mul_self hR hn
      omega

/-- Squared deviation control places every retained sum in the actual central band. -/
theorem positiveGood_band (ws : List Int) (R n : Int) (hR : 0 ≤ R)
    (hn : n ∈ positiveGood ws (R*R)) :
    total ws-R ≤ 2*n ∧ 2*n ≤ total ws+R := by
  have hc : n ∈ centralGood ws (R*R) := (List.mem_filter.mp hn).1
  have hs : (2*n-total ws)*(2*n-total ws) ≤ R*R := by
    simpa using (List.mem_filter.mp hc).2
  have hb := int_square_bounds (2*n-total ws) R hR hs
  omega

#print axioms positive_concentrated_half
#print axioms energy_le_uniform
#print axioms positiveGood_band

end Erdos845Critical
