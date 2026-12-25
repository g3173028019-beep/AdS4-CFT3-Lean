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

attribute [local irreducible] legacyWave wave
set_option maxHeartbeats 50000 in
theorem legacy13 (J:ℚ):legacyWave J 1 3=wave J 1 3:=by
  exact (legacyWave.eq_10 J).trans (wave.eq_2 J 3).symm

#print axioms legacy13
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
