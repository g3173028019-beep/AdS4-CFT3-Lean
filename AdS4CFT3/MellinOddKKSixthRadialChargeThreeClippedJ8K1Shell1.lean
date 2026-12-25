import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 3, depth 6, J=8, k=1, r=1. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ8K1
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell1:
    clipped (7/2) 8 6*radialFactor (7/2) 8 6 1*scaleFactor (7/2) 8 1*
      readout ((7/2:ℚ)+1) (8-2*1) (6-1) 6=-415414413405/2235850293248:=by
  decide +kernel

#print axioms shell1
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ8K1
