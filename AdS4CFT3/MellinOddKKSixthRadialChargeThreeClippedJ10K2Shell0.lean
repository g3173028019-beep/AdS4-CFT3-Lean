import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 3, depth 6, J=10, k=2, r=0. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K2
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell0:
    clipped (7/2) 10 6*radialFactor (7/2) 10 6 0*scaleFactor (7/2) 10 0*
      readout ((7/2:ℚ)+0) (10-2*0) (6-0) 6=8305516683/80320135168:=by
  decide +kernel

#print axioms shell0
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeClippedJ10K2
