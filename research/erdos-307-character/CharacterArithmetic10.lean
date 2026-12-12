import CharacterArithmetic

set_option warningAsError true
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Erdos307.SupportParity

theorem row320_arithmetic :
    ArithmeticChecked 4751 ⟨26145823239997874535829225555811968261872812959149473518231281541517552467177267153992551049889973971975970441327287378296345072096089492068623282143769856009583886030975166806670306391546326075, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row320_arithmetic

theorem row321_arithmetic :
    ArithmeticChecked 4801 ⟨6080213197536337973665377919506503517404356387531733995643806027352572188162782835459703684025534533402489087418590918391489420393928808571760844123134095697503223888367139837462507275552299190, true⟩ := by
  unfold ArithmeticChecked
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply coefficientCheck_sound
    decide +kernel

#print axioms row321_arithmetic

end Erdos307.SupportParity
