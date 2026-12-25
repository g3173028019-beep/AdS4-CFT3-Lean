import AdS4CFT3.MellinOddKKSixthR3Leg0Envelope
import AdS4CFT3.MellinOddKKSixthR3Leg1Envelope
import AdS4CFT3.MellinOddKKSixthR3Leg2Envelope
import AdS4CFT3.MellinOddKKSixthR3Leg3Envelope
/-! # Certified regular physical envelope: q=3, J=6.
The source, the current head and every lower primary were enclosed
independently; the interpolated unknown is the original Ward residual. -/
namespace AdS4CFT3.MellinOddKKSixthR3FixedEnvelope
open MellinOddKKSixthPhysicalPoles (poles)
open MellinOddKKSixthSharedDenominator (Envelope)
set_option maxRecDepth 180000
set_option maxHeartbeats 110000000
theorem bound:Envelope (poles 3) 46 3 3 where
  regular:=by decide +kernel
  boundaryFits:=by decide +kernel
  headFits:=by decide +kernel
  radial:=by
    intro i;fin_cases i
    · exact MellinOddKKSixthR3Leg0Envelope.fits
    · exact MellinOddKKSixthR3Leg1Envelope.fits
    · exact MellinOddKKSixthR3Leg2Envelope.fits
  angular:=MellinOddKKSixthR3Leg3Envelope.fits
#print axioms bound
end AdS4CFT3.MellinOddKKSixthR3FixedEnvelope
