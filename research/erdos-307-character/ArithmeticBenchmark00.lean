import CharacterArithmetic

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos307.SupportParity.Benchmark0
open Erdos307.SupportParity
theorem benchmark : Nat.powMod 7 2 5 = 4 := by decide +kernel
#print axioms benchmark
-- Audit where standard foundational axioms enter the traversal proof.
#print axioms Erdos307.SupportParity.nthPrime
#print axioms Erdos307.SupportParity.checkFrom
#print axioms Erdos307.SupportParity.checkFrom_sound
#print axioms Erdos307.SupportParity.coefficientCheck_sound
#print axioms List.mem_range
#print axioms Bool.and_eq_true_iff
#print axioms beq_iff_eq
end Erdos307.SupportParity.Benchmark0
