import Erdos650Nine
import Erdos650TenTransport

/-!
The target uses the unchanged definitions from the nine-point result.
Both bridges below are definitional; no matching hypothesis is added.
-/

namespace Erdos650

theorem hasMatching_ten_transport_iff (A : Finset ℕ) (x L : ℝ) (r : ℕ) :
    HasMatching A x L r ↔ Erdos650TenTransport.HasMatching A x L r := Iff.rfl

theorem fScale_eq_ten_transport (c : ℝ) (m : ℕ) :
    fScale c m = Erdos650TenTransport.fScale c m := rfl

theorem fScale_three_ten : fScale 3 10 = 10 := by
  rw [fScale_eq_ten_transport]
  exact Erdos650TenTransport.fScale_three_ten

/-- At stride N, the upper endpoint is excluded even when it is a multiple. -/
theorem strict_window_N_endpoint :
    (Finset.Ioo 10 40).filter (fun b => 10 ∣ b) = {20, 30} := by decide

#print axioms hasMatching_ten_transport_iff
#print axioms fScale_eq_ten_transport
#print axioms fScale_three_ten
#print axioms strict_window_N_endpoint

end Erdos650
