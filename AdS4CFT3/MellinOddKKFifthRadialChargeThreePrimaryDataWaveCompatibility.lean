import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryDataWaveCompatibilityLabels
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

theorem legacy_eq (J:ℚ) (i k:ℕ):legacyWave J i k=wave J i k:=
  match i with
  | 0=>match k with
    | 0=>legacy00 J
    | 1=>legacy01 J
    | 2=>legacy02 J
    | 3=>legacy03 J
    | 4=>legacy04 J
    | 5=>legacy05 J
    | n+6=>outside0 J n
  | 1=>match k with
    | 0=>legacy10 J
    | 1=>legacy11 J
    | 2=>legacy12 J
    | 3=>legacy13 J
    | 4=>legacy14 J
    | n+5=>outside1 J n
  | n+2=>legacy_rest J n k

#print axioms legacy_eq
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
