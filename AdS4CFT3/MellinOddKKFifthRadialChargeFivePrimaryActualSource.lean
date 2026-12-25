import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryData
/-! Exact original bare source with original short physical radial weights. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKFifthRadialChargeFivePrimaryData
noncomputable section

theorem source (l:ℕ):exactSource 5 5 l=weight (9/2) (2*l)*raw (2*l:ℕ):=by
  have S:=MellinOddKKFifthRadialClosedSource.actual (by norm_num:1<(5:ℚ)) l
  norm_num only [a₀,show ((5:ℚ)+4)/2=9/2 by norm_num,show (9/2:ℚ)+5=19/2 by norm_num] at S
  have T:=MellinOddKKRelativeWeightShiftProducts.radial (by norm_num:0<(9/2:ℚ)) (2*l) 5
  norm_num only [Nat.cast_ofNat] at T
  calc
    _=weight (19/2) (2*l)*MellinOddKKFifthRadialClosedSource.reducedFive (9/2) (2*l:ℕ):=S
    _=(weight (9/2) (2*l)*MellinOddKKRelativeWeightShiftProducts.radialProduct (9/2) (2*l:ℕ) 5)*
        MellinOddKKFifthRadialClosedSource.reducedFive (9/2) (2*l:ℕ):=congrArg (fun x:ℚ=>x*MellinOddKKFifthRadialClosedSource.reducedFive (9/2) (2*l:ℕ)) T
    _=_:=by unfold raw;ac_rfl

#print axioms source
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryActual
