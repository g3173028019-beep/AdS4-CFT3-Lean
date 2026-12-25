import AdS4CFT3.MellinOddKKFourthRadialChargeThreeInverseData
/-!
# Exact actual finite inverse sum at p=3, fourth depth, r=0, k=1

Every observed numerator comes from the original marked physical
shell. The overlapping short Pochhammer denominators share a
contiguous product. Clear each term exactly, then combine their
true polynomial coefficients without a fitted spin ansatz.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreeReadR0K1
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKFourthRadialChargeThreeInverseData (obsNum shortTerm)
noncomputable section

def den (J:ℚ):ℚ:=(2*J + 4)*(2*J + 5)*(2*J + 6)*(2*J + 7)*(2*J + 8)*(2*J + 9)*(2*J + 10)*(2*J + 11)*(2*J + 12)
theorem den_pos {J:ℚ} (H:8≤J):0<den J:=by
  have J0:0≤J:=by linarith
  unfold den
  positivity

def factor0 (J:ℚ):ℚ:=8*(J + 4)*(J + 5)*(J + 6)*(2*J + 7)*(2*J + 9)*(2*J + 11)
theorem clear0 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 6 0=
      (1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X0.numerator J*factor0 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(6-1)=3 by decide]
  let z:ℚ:=2*(7/2+J-4)+0+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor0 J:=by
    unfold den z factor0
    norm_num [poch]
    ring
  change den J*((1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X0.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor0 J*(((1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X0.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor1 (J:ℚ):ℚ:=16*(J + 2)*(J + 4)*(J + 5)*(J + 6)*(2*J + 9)*(2*J + 11)
theorem clear1 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 6 1=
      (-6:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X1.numerator J*factor1 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(6-1)=3 by decide]
  let z:ℚ:=2*(7/2+J-4)+1+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor1 J:=by
    unfold den z factor1
    norm_num [poch]
    ring
  change den J*((-6:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X1.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor1 J*(((-6:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X1.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor2 (J:ℚ):ℚ:=8*(J + 2)*(J + 5)*(J + 6)*(2*J + 5)*(2*J + 9)*(2*J + 11)
theorem clear2 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 6 2=
      (15:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X2.numerator J*factor2 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(6-1)=3 by decide]
  let z:ℚ:=2*(7/2+J-4)+2+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor2 J:=by
    unfold den z factor2
    norm_num [poch]
    ring
  change den J*((15:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X2.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor2 J*(((15:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X2.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor3 (J:ℚ):ℚ:=16*(J + 2)*(J + 3)*(J + 5)*(J + 6)*(2*J + 5)*(2*J + 11)
theorem clear3 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 6 3=
      (-20:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X3.numerator J*factor3 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(6-1)=3 by decide]
  let z:ℚ:=2*(7/2+J-4)+3+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor3 J:=by
    unfold den z factor3
    norm_num [poch]
    ring
  change den J*((-20:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X3.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor3 J*(((-20:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X3.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor4 (J:ℚ):ℚ:=8*(J + 2)*(J + 3)*(J + 6)*(2*J + 5)*(2*J + 7)*(2*J + 11)
theorem clear4 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 6 4=
      (15:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X4.numerator J*factor4 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(6-1)=3 by decide]
  let z:ℚ:=2*(7/2+J-4)+4+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor4 J:=by
    unfold den z factor4
    norm_num [poch]
    ring
  change den J*((15:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X4.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor4 J*(((15:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X4.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor5 (J:ℚ):ℚ:=16*(J + 2)*(J + 3)*(J + 4)*(J + 6)*(2*J + 5)*(2*J + 7)
theorem clear5 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 6 5=
      (-6:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X5.numerator J*factor5 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(6-1)=3 by decide]
  let z:ℚ:=2*(7/2+J-4)+5+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor5 J:=by
    unfold den z factor5
    norm_num [poch]
    ring
  change den J*((-6:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X5.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor5 J*(((-6:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X5.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor6 (J:ℚ):ℚ:=8*(J + 2)*(J + 3)*(J + 4)*(2*J + 5)*(2*J + 7)*(2*J + 9)
theorem clear6 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 6 6=
      (1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X6.numerator J*factor6 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(6-1)=3 by decide]
  let z:ℚ:=2*(7/2+J-4)+6+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor6 J:=by
    unfold den z factor6
    norm_num [poch]
    ring
  change den J*((1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X6.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor6 J*(((1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X6.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def num (J:ℚ):ℚ:=-81920*J^16/63126063 - 7290880*J^15/63126063 - 296837120*J^14/63126063 - 7321169920*J^13/63126063 - 122066370560*J^12/63126063 - 1453164897280*J^11/63126063 - 12709527554560*J^10/63126063 - 82676349896960*J^9/63126063 - 57093334730560*J^8/9018009 - 1413472673033600*J^7/63126063 - 3519328771640320*J^6/63126063 - 5627180063477120*J^5/63126063 - 1395598351211200*J^4/21042021 + 3626601400320*J^3/91091 + 147556512000*J^2/1183 + 13001472000*J/169

theorem summed {J:ℚ} (H:8≤J):
    ∑x∈range (6+1),shortTerm J 0 6 x=num J/den J:=by
  apply (eq_div_iff (den_pos H).ne').2
  rw [mul_comm,mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clear4 H,clear5 H,clear6 H]
  unfold num factor0 factor1 factor2 factor3 factor4 factor5 factor6
    MellinOddKKFourthRadialChargeThreeObservationR0X0.numerator MellinOddKKFourthRadialChargeThreeObservationR0X1.numerator MellinOddKKFourthRadialChargeThreeObservationR0X2.numerator MellinOddKKFourthRadialChargeThreeObservationR0X3.numerator MellinOddKKFourthRadialChargeThreeObservationR0X4.numerator MellinOddKKFourthRadialChargeThreeObservationR0X5.numerator MellinOddKKFourthRadialChargeThreeObservationR0X6.numerator
  ring

#print axioms summed
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreeReadR0K1
