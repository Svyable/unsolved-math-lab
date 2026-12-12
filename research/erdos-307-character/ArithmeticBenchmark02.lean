import CharacterArithmetic

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos307.SupportParity.Benchmark2
open Erdos307.SupportParity
theorem benchmark : Nat.powMod (optionalAt 0 % 5) 2 5 = signResidue 5 ((18670142354494247444532091747528788876091077092801861091638101731400424598159803504141166635295312650596987661249329924268240116216830443336188961000865827193963380632626166523594151343801275730 : Nat).testBit 0) := by decide +kernel
#print axioms benchmark
end Erdos307.SupportParity.Benchmark2
