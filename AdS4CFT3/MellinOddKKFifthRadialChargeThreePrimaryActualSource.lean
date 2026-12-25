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

set_option maxHeartbeats 100000 in
theorem source (l:ℕ):exactSource 3 5 l=weight (7/2) (2*l)*raw (2*l:ℕ):=by
  have S:=MellinOddKKFifthRadialClosedSource.actual (by norm_num:1<(3:ℚ)) l
  norm_num only [a₀,show ((3:ℚ)+4)/2=7/2 by norm_num,
    show (7/2:ℚ)+5=17/2 by norm_num] at S
  have T:=MellinOddKKRelativeWeightShiftProducts.radial (by norm_num:0<(7/2:ℚ)) (2*l) 5
  norm_num only [Nat.cast_ofNat] at T
  calc
    _=weight (17/2) (2*l)*MellinOddKKFifthRadialClosedSource.reducedFive (7/2) (2*l:ℕ):=S
    _=(weight (7/2) (2*l)*MellinOddKKRelativeWeightShiftProducts.radialProduct (7/2) (2*l:ℕ) 5)*
        MellinOddKKFifthRadialClosedSource.reducedFive (7/2) (2*l:ℕ):=congrArg (fun x:ℚ=>x*MellinOddKKFifthRadialClosedSource.reducedFive (7/2) (2*l:ℕ)) T
    _=_:=by unfold raw;ac_rfl

#print axioms source
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
