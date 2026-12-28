import EccentricPolyaBudget
noncomputable section
namespace EccentricPolya.Ring
open Real Set MeasureTheory intervalIntegral Thin Box
set_option maxHeartbeats 2600000

variable {a H x h L T : ℝ}

theorem pieces (g : Small a H x h) (len : 2097152 ≤ L) (cap : L ≤ 4194304)
    (m : ℕ) (mp : 0 < m) :
    ∃ n, HasSpace 0 (m*L) (weight a H x) n ∧ bill a H x h 0 (m*L) ≤ 4*(n:ℝ) := by
  have lp : 0 < L := by linarith
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases mz : m = 0
    · subst m; simpa using pay g 0 len cap
    have p : 0 < m := Nat.pos_of_ne_zero mz
    have ml : 0 < (m:ℝ)*L := by positivity
    have k : (m:ℝ)*L < m*L+L := by linarith
    obtain ⟨n,w,b⟩ := ih p
    obtain ⟨n',w',b'⟩ := pay g (m*L) len cap
    rw [Nat.cast_succ,add_mul,one_mul]
    refine ⟨n+n',glue ml k w w',?_⟩
    have c := edgeC g.toChart
    unfold bill at *
    rw [← integral_add_adjacent_intervals (bulkInt g.toChart ml.le) (bulkInt g.toChart k.le),
      ← integral_add_adjacent_intervals (c.intervalIntegrable 0 (m*L)) (c.intervalIntegrable _ _),
      Nat.cast_add]
    linarith only [b,b']

theorem globalSpace (g : Small a H x h) (tp : 0 < T) (wrap : H*T = 2*π) :
    ∃ n, HasSpace 0 T (weight a H x) n ∧
      factor h x*(x^2*(1-imageRadius a H 0^2))-x*(2*π)/4096 ≤ 4*(n:ℝ) := by
  have small : H ≤ 1/2097152 := by
    linarith only [g.gap,g.thin,mul_nonneg g.pos.le g.ha]
  have size : 2097152 ≤ T := by
    linarith only [mul_le_mul_of_nonneg_right small tp.le,wrap,two_le_pi]
  let m := ⌊T/2097152⌋₊
  have mp : 0 < m := Nat.floor_pos.mpr (by linarith)
  have mr : 1 ≤ (m:ℝ) := by exact_mod_cast mp
  let L := T/m
  have len : 2097152 ≤ L :=
    (le_div_iff₀ (by positivity : 0 < (m:ℝ))).mpr (by linarith only
      [(show (m:ℝ) ≤ T/2097152 from Nat.floor_le (by positivity))])
  have cap : L ≤ 4194304 :=
    (div_le_iff₀ (by positivity : 0 < (m:ℝ))).mpr (by linarith only
      [(show T/2097152 < (m:ℝ)+1 from Nat.lt_floor_add_one _),mr])
  obtain ⟨n,w,b⟩ := pieces g len cap m mp
  have e : (m:ℝ)*L = T := mul_div_cancel₀ _ (by positivity)
  rw [e] at w b
  unfold bill at b
  rw [total g.toChart tp wrap,perimeter g.toChart wrap] at b
  exact ⟨n,w,b⟩

theorem surplus {r : ℝ} (g : Small a H x (1-r)) (tp : 0 < T) (wrap : H*T = 2*π)
    (hr : 0 < r) (id : imageRadius a H 0 = r)
    (upper : 2048*cost*(1-r)^3*x ≤ 1) :
    ∃ n, HasSpace 0 T (weight a H x) n ∧
      (1-r^2)*x^2+x/1024 ≤ 4*(n:ℝ) := by
  obtain ⟨n,w,b⟩ := globalSpace g tp wrap
  rw [id] at b
  refine ⟨n,w,le_trans ?_ b⟩
  have xp := g.xp
  have p := g.pos
  have rl : r < 1 := by linarith
  have e : 1/(256*(1-r)*x)*(x^2*(1-r^2)) = x*(1+r)/256 := by
    field_simp
    ring
  have err : cost*(1-r)^2*(x^2*(1-r^2)) ≤ x/1024 := by
    have c : 0 ≤ cost := by unfold cost; norm_num
    linarith only [mul_le_mul_of_nonneg_right upper xp.le,
      show 0 ≤ cost*(1-r)^4*x^2 by positivity]
  unfold factor
  linarith only [err,e,mul_le_mul_of_nonneg_left pi_le_four xp.le,mul_pos xp hr,xp]

end EccentricPolya.Ring
#print axioms EccentricPolya.Ring.globalSpace
#print axioms EccentricPolya.Ring.surplus
