import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 3, depth 6, J=8, k=4, r=3. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ8K4
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell3:
    clipped (7/2) 8 6*radialFactor (7/2) 8 6 3*scaleFactor (7/2) 8 3*
      readout ((7/2:ℚ)+3) (8-2*3) (6-3) 0=3699200/35096061:=by
  decide +kernel

#print axioms shell3
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ8K4
