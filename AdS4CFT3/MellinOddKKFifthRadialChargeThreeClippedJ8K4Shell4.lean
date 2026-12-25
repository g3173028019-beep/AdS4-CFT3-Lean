import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 3, depth 5, J=8, k=4, r=4. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ8K4
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell4:
    clipped (7/2) 8 5*radialFactor (7/2) 8 5 4*scaleFactor (7/2) 8 4*
      readout ((7/2:ℚ)+4) (8-2*4) (5-4) 0=122880000/121892771:=by
  decide +kernel

#print axioms shell4
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ8K4
