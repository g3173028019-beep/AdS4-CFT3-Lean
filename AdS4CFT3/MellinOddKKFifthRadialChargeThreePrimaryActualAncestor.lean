import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActualHeads
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActualTransfer
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
import AdS4CFT3.MellinOddKKUniversalPhysicalResidueAssembly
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


theorem ancestor_contribution (i k l:ℕ) (I:i≤4) (K:k≤5-i):
    entry 3 5 l i (l+k)=weight (7/2) (2*l)*ancestor (2*l:ℕ) i k:=by
  exact MellinOddKKUniversalPhysicalResidueAssembly.ancestor_exact 3 5 l i k
    (by norm_num:0<(7/2:ℚ)) older wave (oldHead i (l+k) I) (actualTransfer i k l I K)

#print axioms ancestor_contribution
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
