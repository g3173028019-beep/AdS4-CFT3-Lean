import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 5, depth 5, J=8, k=4, r=4. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K4
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell4:
    clipped (9/2) 8 5*radialFactor (9/2) 8 5 4*scaleFactor (9/2) 8 4*
      readout ((9/2:ℚ)+4) (8-2*4) (5-4) 0=2651586560/2171499759:=by
  decide +kernel

#print axioms shell4
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K4
