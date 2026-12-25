import AdS4CFT3.MellinOddKKThirdRadialClippedShellJ4K2R0Obs0
import AdS4CFT3.MellinOddKKClippedRadialNormalizer
/-! Original clipped d=3 shell r=0, J=4, target J−4. -/
namespace AdS4CFT3.MellinOddKKThirdRadialClippedShellJ4K2R0
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
open MellinOddKKFiniteEnvelopeInverse (inverse)
open MellinOddKKClosedCollinearInverse (scalar)
open MellinOddKKClippedRadialNormalizer (clipped rawZero)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
noncomputable section
def val (A:ℚ):ℚ:=9*(A+2)*(A+4)/(A*(A+1)*(A+3)*(2*A+9)*(4*A+7))
set_option maxHeartbeats 4000000 in
theorem physical {A:ℚ} (hA:1/2<A):
    clipped A 4 3*radialFactor A 4 3 0*scaleFactor A 4 0*
      readout (A+0) 4 3 0=val A:=by
  have A0:0<A:=by linarith
  unfold readout inverse
  dsimp only
  norm_num [sum_range_succ]
  rw [(show observed A 4 3 0=MellinOddKKThirdRadialClippedShellJ4K2R0Obs0.val A by simpa only [add_zero] using MellinOddKKThirdRadialClippedShellJ4K2R0Obs0.exact hA)]
  unfold val MellinOddKKThirdRadialClippedShellJ4K2R0Obs0.val clipped
  rw [ite_eq_right (by decide)]
  unfold rawZero radialFactor scaleFactor
  try unfold scalar
  norm_num [poch,Nat.descFactorial_succ]
  field_simp (disch:=first | positivity | linarith) <;> ring
#print axioms physical
end
end AdS4CFT3.MellinOddKKThirdRadialClippedShellJ4K2R0
