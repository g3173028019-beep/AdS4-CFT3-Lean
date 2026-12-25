import AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryData
/-! Exact original bare source with original short physical radial weights. -/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKFourthRadialChargeSevenPrimaryData
noncomputable section

theorem source (l:ℕ):exactSource 7 4 l=weight (11/2) (2*l)*raw (2*l:ℕ):=by
  have S:=MellinOddKKFourthRadialClosedSource.actual (by norm_num:1<(7:ℚ)) l
  norm_num only [a₀,show ((7:ℚ)+4)/2=11/2 by norm_num,show (11/2:ℚ)+4=19/2 by norm_num] at S
  have T:=MellinOddKKRelativeWeightShiftProducts.radial (by norm_num:0<(11/2:ℚ)) (2*l) 4
  norm_num only [Nat.cast_ofNat] at T
  calc
    _=weight (19/2) (2*l)*MellinOddKKFourthRadialClosedSource.reducedFour (11/2) (2*l:ℕ):=S
    _=(weight (11/2) (2*l)*MellinOddKKRelativeWeightShiftProducts.radialProduct (11/2) (2*l:ℕ) 4)*
        MellinOddKKFourthRadialClosedSource.reducedFour (11/2) (2*l:ℕ):=congrArg (fun x:ℚ=>x*MellinOddKKFourthRadialClosedSource.reducedFour (11/2) (2*l:ℕ)) T
    _=_:=by unfold raw;ac_rfl

#print axioms source
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenPrimaryActual
