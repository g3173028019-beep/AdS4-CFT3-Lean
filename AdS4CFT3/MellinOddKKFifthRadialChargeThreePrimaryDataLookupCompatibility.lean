import AdS4CFT3.MellinOddKKAbstractFiniteWaveLookup
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
/-!
# Physical instantiation of the abstract finite wave table

Each of the eleven literal original physical table entries is the
corresponding existing AllWaves.W application, and the old table
has the stated zero fallback (separate exact source-level receipt).
The universal table theorem is instantiated with these actual
physical functions; their zero fallbacks are proved from their
original definitions. No evaluation of the physical wave values
at allowed labels is required here. This is not presented as a
direct kernel theorem equating legacyWave and wave by conversion.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
open MellinOddKKAbstractFiniteWaveLookup (six five six_eq five_eq)
noncomputable section

theorem physicalFallback0 (J:ℚ) (n:ℕ):
    MellinOddKKFifthRadialChargeThreeAllWaves.W J (n+6)=0:=by
  rfl

theorem physicalFallback1 (J:ℚ) (n:ℕ):
    MellinOddKKFourthRadialChargeFiveAllWaves.W J (n+5)=0:=by
  rfl

attribute [local irreducible] MellinOddKKFifthRadialChargeThreeAllWaves.W
attribute [local irreducible] MellinOddKKFourthRadialChargeFiveAllWaves.W

theorem abstractPhysical0 (J:ℚ) (k:ℕ):
    six (MellinOddKKFifthRadialChargeThreeAllWaves.W J) k=
      MellinOddKKFifthRadialChargeThreeAllWaves.W J k:=
  six_eq _ (physicalFallback0 J) k

theorem abstractPhysical1 (J:ℚ) (k:ℕ):
    five (MellinOddKKFourthRadialChargeFiveAllWaves.W J) k=
      MellinOddKKFourthRadialChargeFiveAllWaves.W J k:=
  five_eq _ (physicalFallback1 J) k

#print axioms physicalFallback0
#print axioms physicalFallback1
#print axioms abstractPhysical0
#print axioms abstractPhysical1
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
