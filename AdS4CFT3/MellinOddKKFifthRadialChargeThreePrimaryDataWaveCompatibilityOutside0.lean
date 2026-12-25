import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
/-!
# Exact compatibility of the original finite physical wave table

The original archived table is retained verbatim as legacyWave.
Only its first two branches now call the independently proved
physical wave family directly, avoiding deep definitional
normalization at every use. Check every old allowed label, the
unchanged zero fallback, and every remaining branch. No numeric
or normalized physical coefficient has changed.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
noncomputable section

attribute [local irreducible] MellinOddKKFifthRadialChargeThreeAllWaves.W
attribute [local irreducible] MellinOddKKFourthRadialChargeFiveAllWaves.W

attribute [local reducible] MellinOddKKFifthRadialChargeThreeAllWaves.W in
theorem outside0 (J:ℚ) (k:ℕ):legacyWave J 0 (k+6)=wave J 0 (k+6):=by
  rfl

#print axioms outside0
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
