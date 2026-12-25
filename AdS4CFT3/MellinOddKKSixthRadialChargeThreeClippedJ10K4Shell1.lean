import AdS4CFT3.MellinOddKKClippedRadialShiftTransport
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K3Shell0
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 3, depth 6, J=10, k=4, r=1. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K4
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell1:
    clipped (7/2) 10 6*radialFactor (7/2) 10 6 1*scaleFactor (7/2) 10 1*
      readout ((7/2:ℚ)+1) (10-2*1) (6-1) 2=330480/1772771:=by
  apply MellinOddKKClippedRadialShiftTransport.exact_shift (7/2) 10 6 0 2
    (-72675/3292289) (330480/1772771) (by decide)
  · simpa only [show (7/2:ℚ)+1=9/2 by norm_num,
      show (10:ℕ)-2=8 by decide,show (6:ℕ)-1=5 by decide,
      Nat.cast_zero,add_zero,mul_zero,Nat.sub_zero] using
      AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K3.shell0
  · norm_num [clipped,MellinOddKKClippedRadialNormalizer.rawZero,radialFactor,scaleFactor,
      MellinOddKKCompositionQuadrature.poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
  · norm_num [clipped,MellinOddKKClippedRadialNormalizer.rawZero,radialFactor,scaleFactor,
      MellinOddKKCompositionQuadrature.poch,Nat.descFactorial_succ,Nat.descFactorial_zero]

#print axioms shell1
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K4
