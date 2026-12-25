import AdS4CFT3.MellinOddKKSixthPhysicalPoles
/-! # Sixth shell q=5, physical radial ancestor i=5.
All angular/trace terms in each allowed source spin fit the same
external-pole denominator after the proved Newton support cutoff. -/
namespace AdS4CFT3.MellinOddKKSixthR5Leg5Envelope
open MellinOddKKSixthPhysicalPoles (poles)
open MellinOddKKSixthSharedDenominator (Fits Layer)
set_option maxRecDepth 180000
set_option maxHeartbeats 110000000
private theorem spin0:Layer (poles 5) 44 5 0 0 2:=by decide +kernel
theorem fits:∀j:Fin 1,Layer (poles 5) 44 5 j 0 2:=by
  intro j;fin_cases j
  · exact spin0
end AdS4CFT3.MellinOddKKSixthR5Leg5Envelope
