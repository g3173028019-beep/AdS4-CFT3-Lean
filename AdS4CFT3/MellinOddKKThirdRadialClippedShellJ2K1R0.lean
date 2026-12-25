import AdS4CFT3.MellinOddKKThirdRadialClippedShellJ2K1R0Obs0
import AdS4CFT3.MellinOddKKClippedRadialNormalizer
/-! Original clipped d=3 shell r=0, J=2, target J−2. -/
namespace AdS4CFT3.MellinOddKKThirdRadialClippedShellJ2K1R0
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
open MellinOddKKFiniteEnvelopeInverse (inverse)
open MellinOddKKClosedCollinearInverse (scalar)
open MellinOddKKClippedRadialNormalizer (clipped rawZero)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
noncomputable section
def val (A:ℚ):ℚ:=-(A+1)*(A+2)^3*(A+3)/(2*A*(2*A+5)*(2*A+7)*(4*A+3)*(4*A+5))
set_option maxHeartbeats 4000000 in
theorem physical {A:ℚ} (hA:1/2<A):
    clipped A 2 3*radialFactor A 2 3 0*scaleFactor A 2 0*
      readout (A+0) 2 3 0=val A:=by
  have A0:0<A:=by linarith
  unfold readout inverse
  dsimp only
  norm_num [sum_range_succ]
  rw [(show observed A 2 3 0=MellinOddKKThirdRadialClippedShellJ2K1R0Obs0.val A by simpa only [add_zero] using MellinOddKKThirdRadialClippedShellJ2K1R0Obs0.exact hA)]
  unfold val MellinOddKKThirdRadialClippedShellJ2K1R0Obs0.val clipped
  rw [ite_eq_right (by decide)]
  unfold rawZero radialFactor scaleFactor
  try unfold scalar
  norm_num [poch,Nat.descFactorial_succ]
  field_simp (disch:=first | positivity | linarith) <;> ring
#print axioms physical
end
end AdS4CFT3.MellinOddKKThirdRadialClippedShellJ2K1R0
