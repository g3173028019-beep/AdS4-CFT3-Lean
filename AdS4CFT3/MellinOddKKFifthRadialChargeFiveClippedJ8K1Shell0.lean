import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 5, depth 5, J=8, k=1, r=0. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K1
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell0:
    clipped (9/2) 8 5*radialFactor (9/2) 8 5 0*scaleFactor (9/2) 8 0*
      readout ((9/2:ℚ)+0) (8-2*0) (5-0) 6=-217891641375/3281651236864:=by
  decide +kernel

#print axioms shell0
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K1
