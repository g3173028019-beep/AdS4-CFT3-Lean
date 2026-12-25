import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryDataLookupCompatibility
/-!
# Actual original charge-3, inward-5 physical absolute residue

The original projected physical recurrence attaches every
independently verified Ward ancestor, at its true shifted spin.
No primary value at this inward order is assumed.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKRelativePhysicalTransfer (factored relative)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKFifthRadialChargeThreePrimaryData
open MellinOddKKThirdRadialRelativeClosed
noncomputable section
attribute [local irreducible] MellinOddKKFifthRadialChargeThreeAllWaves.W

theorem wave_index0 (J:ℚ) (k:ℕ) (K:k≤5):
    wave J 0 k=MellinOddKKFifthRadialChargeThreeAllWaves.W J k:=by rfl

#print axioms wave_index0
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
