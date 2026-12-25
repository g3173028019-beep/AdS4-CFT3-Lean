import AdS4CFT3.MellinOddKKThirdRadialClippedShellJ4K2R2Obs0
import AdS4CFT3.MellinOddKKClippedRadialNormalizer
/-! Original clipped d=3 shell r=2, J=4, target J−4. -/
namespace AdS4CFT3.MellinOddKKThirdRadialClippedShellJ4K2R2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
open MellinOddKKFiniteEnvelopeInverse (inverse)
open MellinOddKKClosedCollinearInverse (scalar)
open MellinOddKKClippedRadialNormalizer (clipped rawZero)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
noncomputable section
def val (A:ℚ):ℚ:=3*(A+2)^2*(2*A-1)*(2*A+1)*(2*A+7)/(35*A*(A+1)*(A+3)*(4*A+7))
set_option maxHeartbeats 4000000 in
theorem physical {A:ℚ} (hA:1/2<A):
    clipped A 4 3*radialFactor A 4 3 2*scaleFactor A 4 2*
      readout (A+2) 0 1 0=val A:=by
  have A0:0<A:=by linarith
  unfold readout inverse
  dsimp only
  norm_num [sum_range_succ]
  rw [MellinOddKKThirdRadialClippedShellJ4K2R2Obs0.exact hA]
  unfold val MellinOddKKThirdRadialClippedShellJ4K2R2Obs0.val clipped
  rw [ite_eq_right (by decide)]
  unfold rawZero radialFactor scaleFactor
  try unfold scalar
  norm_num [poch,Nat.descFactorial_succ]
  field_simp (disch:=first | positivity | linarith) <;> ring
#print axioms physical
end
end AdS4CFT3.MellinOddKKThirdRadialClippedShellJ4K2R2
