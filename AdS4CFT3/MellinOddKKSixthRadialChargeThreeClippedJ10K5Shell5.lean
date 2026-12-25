import AdS4CFT3.MellinOddKKClippedRadialShiftTransport
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K4Shell4
import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 3, depth 6, J=10, k=5, r=5. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K5
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell5:
    clipped (7/2) 10 6*radialFactor (7/2) 10 6 5*scaleFactor (7/2) 10 5*
      readout ((7/2:ℚ)+5) (10-2*5) (6-5) 0=-71303168/65303095:=by
  apply MellinOddKKClippedRadialShiftTransport.exact_shift (7/2) 10 6 4 0
    (2651586560/2171499759) (-71303168/65303095) (by decide)
  · simpa only [show (7/2:ℚ)+1=9/2 by norm_num,
      show (10:ℕ)-2=8 by decide,show (6:ℕ)-1=5 by decide,
      show ((4:ℕ):ℚ)=4 by norm_num,Nat.cast_ofNat] using
      AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K4.shell4
  · norm_num [clipped,MellinOddKKClippedRadialNormalizer.rawZero,radialFactor,scaleFactor,
      MellinOddKKCompositionQuadrature.poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
  · norm_num [clipped,MellinOddKKClippedRadialNormalizer.rawZero,radialFactor,scaleFactor,
      MellinOddKKCompositionQuadrature.poch,Nat.descFactorial_succ,Nat.descFactorial_zero]

#print axioms shell5
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K5
