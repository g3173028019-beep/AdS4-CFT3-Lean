import AdS4CFT3.MellinOddKKSixthPhysicalPoles
/-! # Sixth shell q=5, physical radial ancestor i=1.
All angular/trace terms in each allowed source spin fit the same
external-pole denominator after the proved Newton support cutoff. -/
namespace AdS4CFT3.MellinOddKKSixthR5Leg1Envelope
open MellinOddKKSixthPhysicalPoles (poles)
open MellinOddKKSixthSharedDenominator (Fits Layer)
set_option maxRecDepth 180000
set_option maxHeartbeats 110000000
private theorem spin0:Layer (poles 5) 44 1 0 4 2:=by decide +kernel
private theorem spin2:Layer (poles 5) 44 1 1 4 2:=by decide +kernel
private theorem spin4:Layer (poles 5) 44 1 2 4 2:=by decide +kernel
private theorem spin6:Layer (poles 5) 44 1 3 4 2:=by decide +kernel
private theorem spin8:Layer (poles 5) 44 1 4 4 2:=by decide +kernel
private theorem spin10:Layer (poles 5) 44 1 5 4 2:=by decide +kernel
theorem fits:∀j:Fin 6,Layer (poles 5) 44 1 j 4 2:=by
  intro j;fin_cases j
  · exact spin0
  · exact spin2
  · exact spin4
  · exact spin6
  · exact spin8
  · exact spin10
end AdS4CFT3.MellinOddKKSixthR5Leg1Envelope
