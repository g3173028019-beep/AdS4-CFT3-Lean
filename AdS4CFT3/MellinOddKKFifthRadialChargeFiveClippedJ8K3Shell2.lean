import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 5, depth 5, J=8, k=3, r=2. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K3
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell2:
    clipped (9/2) 8 5*radialFactor (9/2) 8 5 2*scaleFactor (9/2) 8 2*
      readout ((9/2:ℚ)+2) (8-2*2) (5-2) 2=-289408/306735:=by
  decide +kernel

#print axioms shell2
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K3
