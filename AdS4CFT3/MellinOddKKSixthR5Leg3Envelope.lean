import AdS4CFT3.MellinOddKKSixthPhysicalPoles
/-! # Sixth shell q=5, physical radial ancestor i=3.
All angular/trace terms in each allowed source spin fit the same
external-pole denominator after the proved Newton support cutoff. -/
namespace AdS4CFT3.MellinOddKKSixthR5Leg3Envelope
open MellinOddKKSixthPhysicalPoles (poles)
open MellinOddKKSixthSharedDenominator (Fits Layer)
set_option maxRecDepth 180000
set_option maxHeartbeats 110000000
private theorem spin0:Layer (poles 5) 44 3 0 2 2:=by decide +kernel
private theorem spin2:Layer (poles 5) 44 3 1 2 2:=by decide +kernel
private theorem spin4:Layer (poles 5) 44 3 2 2 2:=by decide +kernel
private theorem spin6:Layer (poles 5) 44 3 3 2 2:=by decide +kernel
theorem fits:∀j:Fin 4,Layer (poles 5) 44 3 j 2 2:=by
  intro j;fin_cases j
  · exact spin0
  · exact spin2
  · exact spin4
  · exact spin6
end AdS4CFT3.MellinOddKKSixthR5Leg3Envelope
