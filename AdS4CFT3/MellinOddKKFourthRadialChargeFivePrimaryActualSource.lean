import AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryData
/-!
# Actual original charge-5, inward-4 physical absolute residue

The original projected physical recurrence attaches every
independently verified Ward ancestor, at its true shifted spin.
No primary value at this inward order is assumed.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKRelativePhysicalTransfer (factored relative)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKFourthRadialChargeFivePrimaryData
open MellinOddKKThirdRadialRelativeClosed
noncomputable section

set_option maxHeartbeats 100000 in
theorem source (l:ℕ):exactSource 5 4 l=weight (9/2) (2*l)*raw (2*l:ℕ):=by
  have S:=MellinOddKKFourthRadialClosedSource.actual (by norm_num:1<(5:ℚ)) l
  norm_num only [a₀,show ((5:ℚ)+4)/2=9/2 by norm_num,
    show (9/2:ℚ)+4=17/2 by norm_num] at S
  have T:=MellinOddKKRelativeWeightShiftProducts.radial (by norm_num:0<(9/2:ℚ)) (2*l) 4
  norm_num only [Nat.cast_ofNat] at T
  calc
    _=weight (17/2) (2*l)*MellinOddKKFourthRadialClosedSource.reducedFour (9/2) (2*l:ℕ):=S
    _=(weight (9/2) (2*l)*MellinOddKKRelativeWeightShiftProducts.radialProduct (9/2) (2*l:ℕ) 4)*
        MellinOddKKFourthRadialClosedSource.reducedFour (9/2) (2*l:ℕ):=congrArg (fun x:ℚ=>x*MellinOddKKFourthRadialClosedSource.reducedFour (9/2) (2*l:ℕ)) T
    _=_:=by unfold raw;ac_rfl

#print axioms source
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFivePrimaryActual
