import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 3, depth 5, J=8, k=3, r=1. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ8K3
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell1:
    clipped (7/2) 8 5*radialFactor (7/2) 8 5 1*scaleFactor (7/2) 8 1*
      readout ((7/2:ℚ)+1) (8-2*1) (5-1) 2=-13685/59334:=by
  decide +kernel

#print axioms shell1
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ8K3
