import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 3, depth 5, J=8, k=3, r=2. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ8K3
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell2:
    clipped (7/2) 8 5*radialFactor (7/2) 8 5 2*scaleFactor (7/2) 8 2*
      readout ((7/2:ℚ)+2) (8-2*2) (5-2) 2=-361760/385671:=by
  decide +kernel

#print axioms shell2
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ8K3
