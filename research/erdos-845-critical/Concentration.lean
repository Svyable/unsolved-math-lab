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
end Erdos845Critical
