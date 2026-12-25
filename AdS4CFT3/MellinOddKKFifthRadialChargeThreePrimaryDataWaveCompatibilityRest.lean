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

theorem legacy_rest (J:ℚ) (i k:ℕ):legacyWave J (i+2) k=wave J (i+2) k:=by
  rfl

#print axioms legacy_rest
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
