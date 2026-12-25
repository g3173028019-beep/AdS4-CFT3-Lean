import AdS4CFT3.MellinOddKKSixthR4Leg0Envelope
import AdS4CFT3.MellinOddKKSixthR4Leg1Envelope
import AdS4CFT3.MellinOddKKSixthR4Leg2Envelope
import AdS4CFT3.MellinOddKKSixthR4Leg3Envelope
import AdS4CFT3.MellinOddKKSixthR4Leg4Envelope
/-! # Certified regular physical envelope: q=4, J=4.
The source, the current head and every lower primary were enclosed
independently; the interpolated unknown is the original Ward residual. -/
namespace AdS4CFT3.MellinOddKKSixthR4FixedEnvelope
open MellinOddKKSixthPhysicalPoles (poles)
open MellinOddKKSixthSharedDenominator (Envelope)
set_option maxRecDepth 180000
set_option maxHeartbeats 110000000
theorem bound:Envelope (poles 4) 45 4 2 where
  regular:=by decide +kernel
  boundaryFits:=by decide +kernel
  headFits:=by decide +kernel
  radial:=by
    intro i;fin_cases i
    · exact MellinOddKKSixthR4Leg0Envelope.fits
    · exact MellinOddKKSixthR4Leg1Envelope.fits
    · exact MellinOddKKSixthR4Leg2Envelope.fits
    · exact MellinOddKKSixthR4Leg3Envelope.fits
  angular:=MellinOddKKSixthR4Leg4Envelope.fits
#print axioms bound
end AdS4CFT3.MellinOddKKSixthR4FixedEnvelope
