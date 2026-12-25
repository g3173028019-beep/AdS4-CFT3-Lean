import AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryData
/-! Exact already proved earlier absolute head at charge 3, radial 5. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActual
open Finset
open MellinOddKKChargeReadout (a₀ spectrum head₀)
open MellinOddKKCollinearDirectIncoming (weight)
open MellinOddKKClosedProjectedRecurrence (exactSource)
open MellinOddKKRationalPhysicalProjection (transfer)
open MellinOddKKProjectedRadialRecursion (entry)
open MellinOddKKSixthRadialChargeThreePrimaryData
noncomputable section

theorem oldHead5 (l:ℕ):
    spectrum 3 5 l*head₀ 3 5 (2*l)=weight (7/2) (2*l)*older (2*l:ℕ) 5:=by
  have G:=MellinOddKKFifthRadialChargeThreePrimaryGain.actual l
  have H:=MellinOddKKFifthRadialChargeThreePrimaryGain.heads (2*l)
  have L:=MellinOddKKSecondRadialActualAncestors.leadingHead 3 l (by norm_num)
  norm_num only [a₀,Nat.cast_ofNat,show ((3:ℚ)+4)/2=7/2 by norm_num] at L
  calc
    _=(spectrum 3 0 l*MellinOddKKFifthRadialChargeThreePrimaryData.gain (2*l:ℕ))*
       (head₀ 3 0 (2*l)*MellinOddKKFifthRadialChargeThreePrimaryData.headRatio (2*l:ℕ)):=congrArg₂ (·*·) G H
    _=(spectrum 3 0 l*head₀ 3 0 (2*l))*
       (MellinOddKKFifthRadialChargeThreePrimaryData.gain (2*l:ℕ)*MellinOddKKFifthRadialChargeThreePrimaryData.headRatio (2*l:ℕ)):=by ac_rfl
    _=weight (7/2) (2*l)*(MellinOddKKFifthRadialChargeThreePrimaryData.gain (2*l:ℕ)*MellinOddKKFifthRadialChargeThreePrimaryData.headRatio (2*l:ℕ)):=by
      exact congrArg (fun x:ℚ=>x*(MellinOddKKFifthRadialChargeThreePrimaryData.gain (2*l:ℕ)*MellinOddKKFifthRadialChargeThreePrimaryData.headRatio (2*l:ℕ))) L
    _=_:=by simp only [older]

#print axioms oldHead5
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreePrimaryActual
