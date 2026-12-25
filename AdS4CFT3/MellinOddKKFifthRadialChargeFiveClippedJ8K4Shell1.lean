import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 5, depth 5, J=8, k=4, r=1. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K4
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell1:
    clipped (9/2) 8 5*radialFactor (9/2) 8 5 1*scaleFactor (9/2) 8 1*
      readout ((9/2:ℚ)+1) (8-2*1) (5-1) 0=17408/2420847:=by
  decide +kernel

#print axioms shell1
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K4
