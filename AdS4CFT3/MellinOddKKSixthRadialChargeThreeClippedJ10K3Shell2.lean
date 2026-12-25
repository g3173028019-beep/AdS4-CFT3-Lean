import AdS4CFT3.MellinOddKKClippedRadialShiftTransport
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K2Shell1
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 3, depth 6, J=10, k=3, r=2. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K3
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell2:
    clipped (7/2) 10 6*radialFactor (7/2) 10 6 2*scaleFactor (7/2) 10 2*
      readout ((7/2:ℚ)+2) (10-2*2) (6-2) 4=-698625/344729:=by
  apply MellinOddKKClippedRadialShiftTransport.exact_shift (7/2) 10 6 1 4
    (2785875/5121688) (-698625/344729) (by decide)
  · simpa only [show (7/2:ℚ)+1=9/2 by norm_num,
      show (10:ℕ)-2=8 by decide,show (6:ℕ)-1=5 by decide,
      show ((1:ℕ):ℚ)=1 by norm_num,Nat.cast_ofNat] using
      AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K2.shell1
  · norm_num [clipped,MellinOddKKClippedRadialNormalizer.rawZero,radialFactor,scaleFactor,
      MellinOddKKCompositionQuadrature.poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
  · norm_num [clipped,MellinOddKKClippedRadialNormalizer.rawZero,radialFactor,scaleFactor,
      MellinOddKKCompositionQuadrature.poch,Nat.descFactorial_succ,Nat.descFactorial_zero]

#print axioms shell2
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K3
