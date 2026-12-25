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

theorem oldHead4 (l:ℕ):
    spectrum 3 4 l*head₀ 3 4 (2*l)=weight (7/2) (2*l)*older (2*l:ℕ) 4:=by
  have G:=MellinOddKKFourthRadialChargeThreePrimaryGain.actual l
  have H:=MellinOddKKFourthRadialChargeThreePrimaryGain.heads (2*l)
  have L:=MellinOddRRAllOddChargeThreeThirdActual.head0 l
  calc
    _=(spectrum 3 0 l*MellinOddKKFourthRadialChargeThreePrimaryData.gain (2*l:ℕ))*
       (head₀ 3 0 (2*l)*MellinOddKKFourthRadialChargeThreePrimaryData.headRatio (2*l:ℕ)):=congrArg₂ (·*·) G H
    _=(spectrum 3 0 l*head₀ 3 0 (2*l))*
       (MellinOddKKFourthRadialChargeThreePrimaryData.gain (2*l:ℕ)*
        MellinOddKKFourthRadialChargeThreePrimaryData.headRatio (2*l:ℕ)):=by ac_rfl
    _=weight (7/2) (2*l)*
       (MellinOddKKFourthRadialChargeThreePrimaryData.gain (2*l:ℕ)*
        MellinOddKKFourthRadialChargeThreePrimaryData.headRatio (2*l:ℕ)):=by
      exact congrArg (fun x:ℚ=>x*(MellinOddKKFourthRadialChargeThreePrimaryData.gain (2*l:ℕ)*
        MellinOddKKFourthRadialChargeThreePrimaryData.headRatio (2*l:ℕ))) L
    _=_:=by simp only [older]

#print axioms oldHead4

end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreePrimaryActual
