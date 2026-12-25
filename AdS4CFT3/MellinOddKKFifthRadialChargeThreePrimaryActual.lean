import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActualHeads
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActualTransfer
import AdS4CFT3.MellinOddKKUniversalPhysicalResidueAssembly
import AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryData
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


theorem actualResidual (l:ℕ):
    spectrum 3 5 l=weight (7/2) (2*l)*residue (2*l:ℕ)/head₀ 3 5 (2*l):=by
  have E:=MellinOddKKUniversalPhysicalResidueAssembly.physical 3 5 l (by norm_num)
    (by norm_num:0<(7/2:ℚ)) raw older wave (source l)
    (fun i I k K=>oldHead i (l+k) (by have:=mem_range.mp I;omega))
    (fun i I k K=>actualTransfer i k l (by have:=mem_range.mp I;omega)
      (by have:=mem_range.mp K;omega))
  exact E

#print axioms actualResidual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
