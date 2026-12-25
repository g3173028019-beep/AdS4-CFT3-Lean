import AdS4CFT3.MellinOddKKSixthPhysicalPoles
/-! # Sixth shell q=6, physical radial ancestor i=0.
All angular/trace terms in each allowed source spin fit the same
external-pole denominator after the proved Newton support cutoff. -/
namespace AdS4CFT3.MellinOddKKSixthR6Leg0Envelope
open MellinOddKKSixthPhysicalPoles (poles)
open MellinOddKKSixthSharedDenominator (Fits Layer)
set_option maxRecDepth 180000
set_option maxHeartbeats 110000000
private theorem spin0:Layer (poles 6) 43 0 0 6 0:=by decide +kernel
private theorem spin2:Layer (poles 6) 43 0 1 6 0:=by decide +kernel
private theorem spin4:Layer (poles 6) 43 0 2 6 0:=by decide +kernel
private theorem spin6:Layer (poles 6) 43 0 3 6 0:=by decide +kernel
private theorem spin8:Layer (poles 6) 43 0 4 6 0:=by decide +kernel
private theorem spin10:Layer (poles 6) 43 0 5 6 0:=by decide +kernel
private theorem spin12:Layer (poles 6) 43 0 6 6 0:=by decide +kernel
theorem fits:∀j:Fin 7,Layer (poles 6) 43 0 j 6 0:=by
  intro j;fin_cases j
  · exact spin0
  · exact spin2
  · exact spin4
  · exact spin6
  · exact spin8
  · exact spin10
  · exact spin12
end AdS4CFT3.MellinOddKKSixthR6Leg0Envelope
