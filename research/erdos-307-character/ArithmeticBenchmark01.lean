import CharacterArithmetic

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos307.SupportParity.Benchmark1
open Erdos307.SupportParity
theorem benchmark : Nat.powMod ((forcedProduct / 5) % 5) 2 5 = signResidue 5 (fixedBit 5) := by decide +kernel
#print axioms benchmark
end Erdos307.SupportParity.Benchmark1
