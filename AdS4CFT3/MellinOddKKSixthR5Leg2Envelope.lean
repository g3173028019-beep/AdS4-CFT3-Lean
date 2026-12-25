import AdS4CFT3.MellinOddKKSixthPhysicalPoles
/-! # Sixth shell q=5, physical radial ancestor i=2.
All angular/trace terms in each allowed source spin fit the same
external-pole denominator after the proved Newton support cutoff. -/
namespace AdS4CFT3.MellinOddKKSixthR5Leg2Envelope
open MellinOddKKSixthPhysicalPoles (poles)
open MellinOddKKSixthSharedDenominator (Fits Layer)
set_option maxRecDepth 180000
set_option maxHeartbeats 110000000
private theorem spin0:Layer (poles 5) 44 2 0 3 2:=by decide +kernel
private theorem spin2:Layer (poles 5) 44 2 1 3 2:=by decide +kernel
private theorem spin4:Layer (poles 5) 44 2 2 3 2:=by decide +kernel
private theorem spin6:Layer (poles 5) 44 2 3 3 2:=by decide +kernel
private theorem spin8:Layer (poles 5) 44 2 4 3 2:=by decide +kernel
theorem fits:∀j:Fin 5,Layer (poles 5) 44 2 j 3 2:=by
  intro j;fin_cases j
  · exact spin0
  · exact spin2
  · exact spin4
  · exact spin6
  · exact spin8
end AdS4CFT3.MellinOddKKSixthR5Leg2Envelope
