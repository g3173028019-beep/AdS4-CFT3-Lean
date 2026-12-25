import AdS4CFT3.MellinOddKKSixthPhysicalPoles
/-! # Sixth shell q=6, physical radial ancestor i=4.
All angular/trace terms in each allowed source spin fit the same
external-pole denominator after the proved Newton support cutoff. -/
namespace AdS4CFT3.MellinOddKKSixthR6Leg4Envelope
open MellinOddKKSixthPhysicalPoles (poles)
open MellinOddKKSixthSharedDenominator (Fits Layer)
set_option maxRecDepth 180000
set_option maxHeartbeats 110000000
private theorem spin0:Layer (poles 6) 43 4 0 2 0:=by decide +kernel
private theorem spin2:Layer (poles 6) 43 4 1 2 0:=by decide +kernel
private theorem spin4:Layer (poles 6) 43 4 2 2 0:=by decide +kernel
theorem fits:∀j:Fin 3,Layer (poles 6) 43 4 j 2 0:=by
  intro j;fin_cases j
  · exact spin0
  · exact spin2
  · exact spin4
end AdS4CFT3.MellinOddKKSixthR6Leg4Envelope
