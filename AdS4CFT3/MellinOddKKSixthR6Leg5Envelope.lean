import AdS4CFT3.MellinOddKKSixthPhysicalPoles
/-! # Sixth shell q=6, physical radial ancestor i=5.
All angular/trace terms in each allowed source spin fit the same
external-pole denominator after the proved Newton support cutoff. -/
namespace AdS4CFT3.MellinOddKKSixthR6Leg5Envelope
open MellinOddKKSixthPhysicalPoles (poles)
open MellinOddKKSixthSharedDenominator (Fits Layer)
set_option maxRecDepth 180000
set_option maxHeartbeats 110000000
private theorem spin0:Layer (poles 6) 43 5 0 1 0:=by decide +kernel
private theorem spin2:Layer (poles 6) 43 5 1 1 0:=by decide +kernel
theorem fits:∀j:Fin 2,Layer (poles 6) 43 5 j 1 0:=by
  intro j;fin_cases j
  · exact spin0
  · exact spin2
end AdS4CFT3.MellinOddKKSixthR6Leg5Envelope
