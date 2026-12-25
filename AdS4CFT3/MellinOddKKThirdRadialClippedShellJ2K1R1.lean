import AdS4CFT3.MellinOddKKThirdRadialClippedShellJ2K1R1Obs0
import AdS4CFT3.MellinOddKKClippedRadialNormalizer
/-! Original clipped d=3 shell r=1, J=2, target J−2. -/
namespace AdS4CFT3.MellinOddKKThirdRadialClippedShellJ2K1R1
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (readout observed)
open MellinOddKKFiniteEnvelopeInverse (inverse)
open MellinOddKKClosedCollinearInverse (scalar)
open MellinOddKKClippedRadialNormalizer (clipped rawZero)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
noncomputable section
def val (A:ℚ):ℚ:=-(A+1)^2*(A+2)^3*(2*A-1)/(6*A*(2*A+5)*(4*A+3)*(4*A+5))
set_option maxHeartbeats 4000000 in
theorem physical {A:ℚ} (hA:1/2<A):
    clipped A 2 3*radialFactor A 2 3 1*scaleFactor A 2 1*
      readout (A+1) 0 2 0=val A:=by
  have A0:0<A:=by linarith
  unfold readout inverse
  dsimp only
  norm_num [sum_range_succ]
  rw [MellinOddKKThirdRadialClippedShellJ2K1R1Obs0.exact hA]
  unfold val MellinOddKKThirdRadialClippedShellJ2K1R1Obs0.val clipped
  rw [ite_eq_right (by decide)]
  unfold rawZero radialFactor scaleFactor
  try unfold scalar
  norm_num [poch,Nat.descFactorial_succ]
  field_simp (disch:=first | positivity | linarith) <;> ring
#print axioms physical
end
end AdS4CFT3.MellinOddKKThirdRadialClippedShellJ2K1R1
