import AdS4CFT3.MellinOddKKSixthR6Leg0Envelope
import AdS4CFT3.MellinOddKKSixthR6Leg1Envelope
import AdS4CFT3.MellinOddKKSixthR6Leg2Envelope
import AdS4CFT3.MellinOddKKSixthR6Leg3Envelope
import AdS4CFT3.MellinOddKKSixthR6Leg4Envelope
import AdS4CFT3.MellinOddKKSixthR6Leg5Envelope
/-! # Certified regular physical envelope: q=6, J=0.
The source, the current head and every lower primary were enclosed
independently; the interpolated unknown is the original Ward residual. -/
namespace AdS4CFT3.MellinOddKKSixthR6FixedEnvelope
open MellinOddKKSixthPhysicalPoles (poles)
open MellinOddKKSixthSharedDenominator (Envelope)
set_option maxRecDepth 180000
set_option maxHeartbeats 110000000
theorem bound:Envelope (poles 6) 43 6 0 where
  regular:=by decide +kernel
  boundaryFits:=by decide +kernel
  headFits:=by decide +kernel
  radial:=by
    intro i;fin_cases i
    · exact MellinOddKKSixthR6Leg0Envelope.fits
    · exact MellinOddKKSixthR6Leg1Envelope.fits
    · exact MellinOddKKSixthR6Leg2Envelope.fits
    · exact MellinOddKKSixthR6Leg3Envelope.fits
    · exact MellinOddKKSixthR6Leg4Envelope.fits
    · exact MellinOddKKSixthR6Leg5Envelope.fits
  angular:=by intro j;exact Fin.elim0 j
#print axioms bound
end AdS4CFT3.MellinOddKKSixthR6FixedEnvelope
