import AdS4CFT3.MellinOddKKSixthR5Leg0Envelope
import AdS4CFT3.MellinOddKKSixthR5Leg1Envelope
import AdS4CFT3.MellinOddKKSixthR5Leg2Envelope
import AdS4CFT3.MellinOddKKSixthR5Leg3Envelope
import AdS4CFT3.MellinOddKKSixthR5Leg4Envelope
import AdS4CFT3.MellinOddKKSixthR5Leg5Envelope
/-! # Certified regular physical envelope: q=5, J=2.
The source, the current head and every lower primary were enclosed
independently; the interpolated unknown is the original Ward residual. -/
namespace AdS4CFT3.MellinOddKKSixthR5FixedEnvelope
open MellinOddKKSixthPhysicalPoles (poles)
open MellinOddKKSixthSharedDenominator (Envelope)
set_option maxRecDepth 180000
set_option maxHeartbeats 110000000
theorem bound:Envelope (poles 5) 44 5 1 where
  regular:=by decide +kernel
  boundaryFits:=by decide +kernel
  headFits:=by decide +kernel
  radial:=by
    intro i;fin_cases i
    · exact MellinOddKKSixthR5Leg0Envelope.fits
    · exact MellinOddKKSixthR5Leg1Envelope.fits
    · exact MellinOddKKSixthR5Leg2Envelope.fits
    · exact MellinOddKKSixthR5Leg3Envelope.fits
    · exact MellinOddKKSixthR5Leg4Envelope.fits
  angular:=MellinOddKKSixthR5Leg5Envelope.fits
#print axioms bound
end AdS4CFT3.MellinOddKKSixthR5FixedEnvelope
