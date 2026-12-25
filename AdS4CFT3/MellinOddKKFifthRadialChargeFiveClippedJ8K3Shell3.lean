import AdS4CFT3.MellinOddKKPrunedShellPhysicalTransfer
/-! Exact clipped original shell at charge 5, depth 5, J=8, k=3, r=3. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K3
open MellinOddKKClippedRadialNormalizer (clipped)
open MellinOddKKGeneralRadialShellRatio (radialFactor scaleFactor)
open MellinOddKKPrunedShellNormalizedReadout (readout)
noncomputable section

theorem shell3:
    clipped (9/2) 8 5*radialFactor (9/2) 8 5 3*scaleFactor (9/2) 8 3*
      readout ((9/2:ℚ)+3) (8-2*3) (5-3) 2=-175960064/25867985:=by
  decide +kernel

#print axioms shell3
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveClippedJ8K3
