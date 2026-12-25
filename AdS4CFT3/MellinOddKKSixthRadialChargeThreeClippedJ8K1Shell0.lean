import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 3, depth 6, J=8, k=1, r=0. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ8K1
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell0:
    clipped (7/2) 8 6*radialFactor (7/2) 8 6 0*scaleFactor (7/2) 8 0*
      readout ((7/2:ℚ)+0) (8-2*0) (6-0) 6=-692357355675/32311642947584:=by
  decide +kernel

#print axioms shell0
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ8K1
