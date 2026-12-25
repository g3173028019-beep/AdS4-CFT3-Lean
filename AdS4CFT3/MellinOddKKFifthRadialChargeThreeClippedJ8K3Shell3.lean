import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 3, depth 5, J=8, k=3, r=3. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ8K3
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell3:
    clipped (7/2) 8 5*radialFactor (7/2) 8 5 3*scaleFactor (7/2) 8 3*
      readout ((7/2:ℚ)+3) (8-2*3) (5-3) 2=-17571200/3471039:=by
  decide +kernel

#print axioms shell3
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeClippedJ8K3
