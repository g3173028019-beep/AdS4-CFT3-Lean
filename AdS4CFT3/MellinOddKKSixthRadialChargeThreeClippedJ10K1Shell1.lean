import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 3, depth 6, J=10, k=1, r=1. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K1
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell1:
    clipped (7/2) 10 6*radialFactor (7/2) 10 6 1*scaleFactor (7/2) 10 1*
      readout ((7/2:ℚ)+1) (10-2*1) (6-1) 8=-1106786596189725/2950640485531648:=by
  decide +kernel

#print axioms shell1
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K1
