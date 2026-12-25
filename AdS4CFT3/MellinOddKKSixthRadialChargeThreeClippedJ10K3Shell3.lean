import AdS4CFT3.MellinOddKKClippedRadialShiftTransport
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K2Shell2
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 3, depth 6, J=10, k=3, r=3. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K3
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell3:
    clipped (7/2) 10 6*radialFactor (7/2) 10 6 3*scaleFactor (7/2) 10 3*
      readout ((7/2:ℚ)+3) (10-2*3) (6-3) 4=-483000/49247:=by
  apply MellinOddKKClippedRadialShiftTransport.exact_shift (7/2) 10 6 2 4
    (227513125/49936458) (-483000/49247) (by decide)
  · simpa only [show (7/2:ℚ)+1=9/2 by norm_num,
      show (10:ℕ)-2=8 by decide,show (6:ℕ)-1=5 by decide,
      Nat.cast_ofNat] using
      AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K2.shell2
  · norm_num [clipped,MellinOddKKClippedRadialNormalizer.rawZero,radialFactor,scaleFactor,
      MellinOddKKCompositionQuadrature.poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
  · norm_num [clipped,MellinOddKKClippedRadialNormalizer.rawZero,radialFactor,scaleFactor,
      MellinOddKKCompositionQuadrature.poch,Nat.descFactorial_succ,Nat.descFactorial_zero]

#print axioms shell3
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K3
