import AdS4CFT3.MellinOddKKClippedRadialShiftTransport
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K1Shell1
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 3, depth 6, J=10, k=2, r=2. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K2
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell2:
    clipped (7/2) 10 6*radialFactor (7/2) 10 6 2*scaleFactor (7/2) 10 2*
      readout ((7/2:ℚ)+2) (10-2*2) (6-2) 6=2702700675/862813952:=by
  apply MellinOddKKClippedRadialShiftTransport.exact_shift (7/2) 10 6 1 6
    (-10777436025/12818950144) (2702700675/862813952) (by decide)
  · simpa only [show (7/2:ℚ)+1=9/2 by norm_num,
      show (10:ℕ)-2=8 by decide,show (6:ℕ)-1=5 by decide,
      show ((1:ℕ):ℚ)=1 by norm_num,Nat.cast_ofNat] using
      AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K1.shell1
  · norm_num [clipped,MellinOddKKClippedRadialNormalizer.rawZero,radialFactor,scaleFactor,
      MellinOddKKCompositionQuadrature.poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
  · norm_num [clipped,MellinOddKKClippedRadialNormalizer.rawZero,radialFactor,scaleFactor,
      MellinOddKKCompositionQuadrature.poch,Nat.descFactorial_succ,Nat.descFactorial_zero]

#print axioms shell2
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K2
