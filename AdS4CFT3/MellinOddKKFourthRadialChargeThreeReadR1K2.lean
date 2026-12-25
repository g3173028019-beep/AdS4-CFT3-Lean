import AdS4CFT3.MellinOddKKFourthRadialChargeThreeInverseData
/-!
# Exact actual finite inverse sum at p=3, fourth depth, r=1, k=2

Every observed numerator comes from the original marked physical
shell. The overlapping short Pochhammer denominators share a
contiguous product. Clear each term exactly, then combine their
true polynomial coefficients without a fitted spin ansatz.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreeReadR1K2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKFourthRadialChargeThreeInverseData (obsNum shortTerm)
noncomputable section

def den (J:ℚ):ℚ:=(2*J + 2)*(2*J + 3)*(2*J + 4)*(2*J + 5)*(2*J + 6)*(2*J + 7)*(2*J + 8)
theorem den_pos {J:ℚ} (H:8≤J):0<den J:=by
  have J0:0≤J:=by linarith
  unfold den
  positivity

def factor0 (J:ℚ):ℚ:=4*(J + 3)*(J + 4)*(2*J + 5)*(2*J + 7)
theorem clear0 {J:ℚ} (H:8≤J):
    den J*shortTerm J 1 4 0=
      (1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR1X0.numerator J*factor0 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*1)-(4-1)=3 by decide]
  let z:ℚ:=2*(7/2+J-4)+0+(4-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor0 J:=by
    unfold den z factor0
    norm_num [poch]
    ring
  change den J*((1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR1X0.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor0 J*(((1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR1X0.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor1 (J:ℚ):ℚ:=8*(J + 1)*(J + 3)*(J + 4)*(2*J + 7)
theorem clear1 {J:ℚ} (H:8≤J):
    den J*shortTerm J 1 4 1=
      (-4:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR1X1.numerator J*factor1 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*1)-(4-1)=3 by decide]
  let z:ℚ:=2*(7/2+J-4)+1+(4-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor1 J:=by
    unfold den z factor1
    norm_num [poch]
    ring
  change den J*((-4:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR1X1.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor1 J*(((-4:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR1X1.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor2 (J:ℚ):ℚ:=4*(J + 1)*(J + 4)*(2*J + 3)*(2*J + 7)
theorem clear2 {J:ℚ} (H:8≤J):
    den J*shortTerm J 1 4 2=
      (6:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR1X2.numerator J*factor2 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*1)-(4-1)=3 by decide]
  let z:ℚ:=2*(7/2+J-4)+2+(4-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor2 J:=by
    unfold den z factor2
    norm_num [poch]
    ring
  change den J*((6:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR1X2.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor2 J*(((6:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR1X2.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor3 (J:ℚ):ℚ:=8*(J + 1)*(J + 2)*(J + 4)*(2*J + 3)
theorem clear3 {J:ℚ} (H:8≤J):
    den J*shortTerm J 1 4 3=
      (-4:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR1X3.numerator J*factor3 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*1)-(4-1)=3 by decide]
  let z:ℚ:=2*(7/2+J-4)+3+(4-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor3 J:=by
    unfold den z factor3
    norm_num [poch]
    ring
  change den J*((-4:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR1X3.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor3 J*(((-4:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR1X3.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor4 (J:ℚ):ℚ:=4*(J + 1)*(J + 2)*(2*J + 3)*(2*J + 5)
theorem clear4 {J:ℚ} (H:8≤J):
    den J*shortTerm J 1 4 4=
      (1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR1X4.numerator J*factor4 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*1)-(4-1)=3 by decide]
  let z:ℚ:=2*(7/2+J-4)+4+(4-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor4 J:=by
    unfold den z factor4
    norm_num [poch]
    ring
  change den J*((1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR1X4.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor4 J*(((1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR1X4.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def num (J:ℚ):ℚ:=-512*J^12/1656369 - 24064*J^11/1656369 - 474752*J^10/1656369 - 1673600*J^9/552123 - 296864*J^8/16731 - 25886944*J^7/552123 + 88942664*J^6/1656369 + 1237329160*J^5/1656369 + 282263368*J^4/150579 + 10553016*J^3/20449 - 354467456*J^2/61347 - 627411680*J/61347 - 111955200/20449

theorem summed {J:ℚ} (H:8≤J):
    ∑x∈range (4+1),shortTerm J 1 4 x=num J/den J:=by
  apply (eq_div_iff (den_pos H).ne').2
  rw [mul_comm,mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clear4 H]
  unfold num factor0 factor1 factor2 factor3 factor4
    MellinOddKKFourthRadialChargeThreeObservationR1X0.numerator MellinOddKKFourthRadialChargeThreeObservationR1X1.numerator MellinOddKKFourthRadialChargeThreeObservationR1X2.numerator MellinOddKKFourthRadialChargeThreeObservationR1X3.numerator MellinOddKKFourthRadialChargeThreeObservationR1X4.numerator
  ring

#print axioms summed
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreeReadR1K2
