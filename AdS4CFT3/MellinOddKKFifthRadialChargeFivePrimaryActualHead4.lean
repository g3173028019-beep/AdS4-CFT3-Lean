import AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryData
/-! Exact already proved earlier absolute head at charge 5, radial 4. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKFifthRadialChargeFivePrimaryData
noncomputable section

theorem oldHead4 (l:ℕ):
    spectrum 5 4 l*head₀ 5 4 (2*l)=weight (9/2) (2*l)*older (2*l:ℕ) 4:=by
  have G:=MellinOddKKFourthRadialChargeFivePrimaryGain.actual l
  have H:=MellinOddKKFourthRadialChargeFivePrimaryGain.heads (2*l)
  have L:=MellinOddKKSecondRadialActualAncestors.leadingHead 5 l (by norm_num)
  norm_num only [a₀,Nat.cast_ofNat,show ((5:ℚ)+4)/2=9/2 by norm_num] at L
  calc
    _=(spectrum 5 0 l*MellinOddKKFourthRadialChargeFivePrimaryData.gain (2*l:ℕ))*
       (head₀ 5 0 (2*l)*MellinOddKKFourthRadialChargeFivePrimaryData.headRatio (2*l:ℕ)):=congrArg₂ (·*·) G H
    _=(spectrum 5 0 l*head₀ 5 0 (2*l))*
       (MellinOddKKFourthRadialChargeFivePrimaryData.gain (2*l:ℕ)*MellinOddKKFourthRadialChargeFivePrimaryData.headRatio (2*l:ℕ)):=by ac_rfl
    _=weight (9/2) (2*l)*(MellinOddKKFourthRadialChargeFivePrimaryData.gain (2*l:ℕ)*MellinOddKKFourthRadialChargeFivePrimaryData.headRatio (2*l:ℕ)):=by
      exact congrArg (fun x:ℚ=>x*(MellinOddKKFourthRadialChargeFivePrimaryData.gain (2*l:ℕ)*MellinOddKKFourthRadialChargeFivePrimaryData.headRatio (2*l:ℕ))) L
    _=_:=by simp only [older]

#print axioms oldHead4
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFivePrimaryActual
