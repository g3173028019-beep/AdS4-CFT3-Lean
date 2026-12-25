import AdS4CFT3.MellinOddKKClippedRadialShiftTransport
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K3Shell3
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 3, depth 6, J=10, k=4, r=4. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K4
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell4:
    clipped (7/2) 10 6*radialFactor (7/2) 10 6 4*scaleFactor (7/2) 10 4*
      readout ((7/2:ℚ)+4) (10-2*4) (6-4) 2=8404992/904475:=by
  apply MellinOddKKClippedRadialShiftTransport.exact_shift (7/2) 10 6 3 2
    (-175960064/25867985) (8404992/904475) (by decide)
  · simpa only [show (7/2:ℚ)+1=9/2 by norm_num,
      show (10:ℕ)-2=8 by decide,show (6:ℕ)-1=5 by decide,
      show ((3:ℕ):ℚ)=3 by norm_num,Nat.cast_ofNat] using
      AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K3.shell3
  · norm_num [clipped,MellinOddKKClippedRadialNormalizer.rawZero,radialFactor,scaleFactor,
      MellinOddKKCompositionQuadrature.poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
  · norm_num [clipped,MellinOddKKClippedRadialNormalizer.rawZero,radialFactor,scaleFactor,
      MellinOddKKCompositionQuadrature.poch,Nat.descFactorial_succ,Nat.descFactorial_zero]

#print axioms shell4
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K4
