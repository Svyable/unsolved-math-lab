import CharacterArithmetic

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos307.SupportParity.Benchmark0
open Erdos307.SupportParity
theorem benchmark : Nat.powMod 7 2 5 = 4 := by decide +kernel
#print axioms benchmark
end Erdos307.SupportParity.Benchmark0
