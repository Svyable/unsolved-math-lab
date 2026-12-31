module
public import Lean
@[expose] public section

namespace SidonTransportCost

/-- Integer absolute value, defined explicitly: the `|x|` notation is
not available under `public import Lean` alone. -/
def iabs (x : Int) : Int := if x < 0 then -x else x

theorem le_iabs (x : Int) : x ≤ iabs x := by
  simp only [iabs]
  split <;> omega

/-- The tail cost of a flux over `n` steps starting at `H`: the sum of
`iabs (J (H + s))` for `s < n`, as a recursive sum (no Finset needed).
In the note this is `∑_{t=H}^{H+n-1} |J(t)|`, the above-window part of
`F(B)`. -/
def descentSum (J : Nat → Int) (H : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => descentSum J H n + iabs (J (H + n))

/-- The linear lower-bound sum `∑_{s<n} (P - s)`, as a recursive sum.
With `P = p` and `n = p` this is `p(p+1)/2` (closed form in the note
and the replay; the Lean statements keep the sum form so the proofs
stay `omega`-only). -/
def linDescentSum (P : Int) : Nat → Int
  | 0 => 0
  | n + 1 => linDescentSum P n + (P - (n : Int))

/-- A flux with steps `≥ -1` cannot drop faster than one per step:
`J (H + s) ≥ p - s` when `J H = p`. The step bound is `η ≥ -1`, i.e.
`r_B ≥ 0`. -/
theorem flux_lower_bound (J : Nat → Int) (H p : Nat)
    (hstep : ∀ t, J t - 1 ≤ J (t + 1)) (hJ : J H = (p : Int)) (s : Nat) :
    (p : Int) - (s : Int) ≤ J (H + s) := by
  induction s with
  | zero =>
    have h0 : H + 0 = H := rfl
    rw [h0]
    omega
  | succ s ih =>
    have h1 : J (H + s) - 1 ≤ J (H + s + 1) := hstep (H + s)
    have h2 : H + (s + 1) = H + s + 1 := by omega
    rw [h2]
    omega

/-- Per-step comparison: if the flux stays above the linear profile,
its absolute tail sum dominates the linear sum. -/
theorem payback_triangle_sum (J : Nat → Int) (H : Nat) (P : Int) (p : Nat)
    (hlb : ∀ s, s < p → (P - (s : Int)) ≤ J (H + s)) :
    linDescentSum P p ≤ descentSum J H p := by
  induction p with
  | zero => simp [linDescentSum, descentSum]
  | succ p ih =>
    have hlb' : ∀ s, s < p → (P - (s : Int)) ≤ J (H + s) :=
      fun s hs => hlb s (Nat.lt_trans hs (Nat.lt_succ_self p))
    have hIH := ih hlb'
    have hlast : (P - (p : Int)) ≤ J (H + p) := hlb p (Nat.lt_succ_self p)
    have hle : J (H + p) ≤ iabs (J (H + p)) := le_iabs _
    have habs : (P - (p : Int)) ≤ iabs (J (H + p)) := by omega
    simp only [linDescentSum, descentSum]
    omega

/-- Payback triangle (TRANSPORT-COST.md §2.1): a flux at plateau `p` at
position `H`, with steps `≥ -1`, pays at least the linear sum over the
next `p` steps. In the application `J` is the Sidon defect flux, `H`
is the first above-window position, `p = J(H) ≥ J(H-1) - 1 ≥
(1/2-o(1))q - 1`, and the linear sum is `p(p+1)/2 ≥ (1/8-o(1))q^2`
(the disjoint-form triangle in the note is `(p-1)p/2`, same leading
term). -/
theorem payback_triangle (J : Nat → Int) (H p : Nat)
    (hstep : ∀ t, J t - 1 ≤ J (t + 1)) (hJ : J H = (p : Int)) :
    linDescentSum (p : Int) p ≤ descentSum J H p := by
  apply payback_triangle_sum
  intro s _
  exact flux_lower_bound J H p hstep hJ s

/-- UB-2 vacuity (TRANSPORT-COST.md §3.3, Obs. 1): if the missing-class
count `Z` fits in `k` fibers of size at most `L` (the finite counting
step `Z ≤ k * L` — proved in the fc fork's `weighted_charge_bound`
and verified numerically in the replay), then the weighted hole mass
`Z * H` never exceeds the charging cap `k * L * H`, for any weights
bounded by `H`. Hence UB-2 never improves on the trivial bound. -/
theorem ub2_vacuous (Z k L H : Nat) (hcount : Z ≤ k * L) :
    Z * H ≤ k * L * H := by
  apply Nat.mul_le_mul_right
  exact hcount

/-- One-fiber gap (TRANSPORT-COST.md §3.3, Obs. 2): the counting bound
`Z ≤ k * L` and the exclusion requirement `L * k < Z` are incompatible
for integers — the needed fiber bound is always at least the forced
one. Asymptotically this is `L ≤ 7` needed vs `L ≥ 8` forced. -/
theorem one_fiber_gap (Z k L : Nat) (hcount : Z ≤ k * L) :
    ¬ (L * k < Z) := by
  intro h
  rw [Nat.mul_comm L k] at h
  omega

end SidonTransportCost

#print axioms SidonTransportCost.iabs
#print axioms SidonTransportCost.le_iabs
#print axioms SidonTransportCost.flux_lower_bound
#print axioms SidonTransportCost.payback_triangle_sum
#print axioms SidonTransportCost.payback_triangle
#print axioms SidonTransportCost.ub2_vacuous
#print axioms SidonTransportCost.one_fiber_gap
