import AdS4CFT3.MellinOddKKFourthRadialChargeThreeInverseData
/-!
# Exact actual finite inverse sum at p=3, fourth depth, r=0, k=2

Every observed numerator comes from the original marked physical
shell. The overlapping short Pochhammer denominators share a
contiguous product. Clear each term exactly, then combine their
true polynomial coefficients without a fitted spin ansatz.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreeReadR0K2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKFourthRadialChargeThreeInverseData (obsNum shortTerm)
noncomputable section

def den (J:ℚ):ℚ:=(2*J + 2)*(2*J + 3)*(2*J + 4)*(2*J + 5)*(2*J + 6)*(2*J + 7)*(2*J + 8)*(2*J + 9)*(2*J + 10)
theorem den_pos {J:ℚ} (H:8≤J):0<den J:=by
  have J0:0≤J:=by linarith
  unfold den
  positivity

def factor0 (J:ℚ):ℚ:=4*(J + 4)*(J + 5)*(2*J + 7)*(2*J + 9)
theorem clear0 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 4 0=
      (1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X0.numerator J*factor0 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(4-1)=5 by decide]
  let z:ℚ:=2*(7/2+J-4)+0+(4-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 5≠0:=(positive Z _).ne'
  have E:den J=poch z 5*factor0 J:=by
    unfold den z factor0
    norm_num [poch]
    ring
  change den J*((1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X0.numerator J/poch z 5)=_
  rw [E]
  calc
    _=factor0 J*(((1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X0.numerator J/poch z 5)*poch z 5):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor1 (J:ℚ):ℚ:=8*(J + 1)*(J + 4)*(J + 5)*(2*J + 9)
theorem clear1 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 4 1=
      (-4:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X1.numerator J*factor1 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(4-1)=5 by decide]
  let z:ℚ:=2*(7/2+J-4)+1+(4-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 5≠0:=(positive Z _).ne'
  have E:den J=poch z 5*factor1 J:=by
    unfold den z factor1
    norm_num [poch]
    ring
  change den J*((-4:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X1.numerator J/poch z 5)=_
  rw [E]
  calc
    _=factor1 J*(((-4:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X1.numerator J/poch z 5)*poch z 5):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor2 (J:ℚ):ℚ:=4*(J + 1)*(J + 5)*(2*J + 3)*(2*J + 9)
theorem clear2 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 4 2=
      (6:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X2.numerator J*factor2 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(4-1)=5 by decide]
  let z:ℚ:=2*(7/2+J-4)+2+(4-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 5≠0:=(positive Z _).ne'
  have E:den J=poch z 5*factor2 J:=by
    unfold den z factor2
    norm_num [poch]
    ring
  change den J*((6:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X2.numerator J/poch z 5)=_
  rw [E]
  calc
    _=factor2 J*(((6:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X2.numerator J/poch z 5)*poch z 5):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor3 (J:ℚ):ℚ:=8*(J + 1)*(J + 2)*(J + 5)*(2*J + 3)
theorem clear3 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 4 3=
      (-4:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X3.numerator J*factor3 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(4-1)=5 by decide]
  let z:ℚ:=2*(7/2+J-4)+3+(4-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 5≠0:=(positive Z _).ne'
  have E:den J=poch z 5*factor3 J:=by
    unfold den z factor3
    norm_num [poch]
    ring
  change den J*((-4:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X3.numerator J/poch z 5)=_
  rw [E]
  calc
    _=factor3 J*(((-4:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X3.numerator J/poch z 5)*poch z 5):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor4 (J:ℚ):ℚ:=4*(J + 1)*(J + 2)*(2*J + 3)*(2*J + 5)
theorem clear4 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 4 4=
      (1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X4.numerator J*factor4 J:=by
  unfold shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(4-1)=5 by decide]
  let z:ℚ:=2*(7/2+J-4)+4+(4-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 5≠0:=(positive Z _).ne'
  have E:den J=poch z 5*factor4 J:=by
    unfold den z factor4
    norm_num [poch]
    ring
  change den J*((1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X4.numerator J/poch z 5)=_
  rw [E]
  calc
    _=factor4 J*(((1:ℚ)*MellinOddKKFourthRadialChargeThreeObservationR0X4.numerator J/poch z 5)*poch z 5):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def num (J:ℚ):ℚ:=4096*J^16/189378189 + 253952*J^15/189378189 + 6889472*J^14/189378189 + 15222784*J^13/27054027 + 339631616*J^12/63126063 + 1995023872*J^11/63126063 + 18460963328*J^10/189378189 - 1655816576*J^9/189378189 - 247419236144*J^8/189378189 - 66752991616*J^7/14567553 - 7691297888*J^6/1912911 + 1916034496*J^5/143143 + 258268030000*J^4/7014007 + 19093383360*J^3/1002001 - 4294472256*J^2/143143 - 602795520*J/20449

theorem summed {J:ℚ} (H:8≤J):
    ∑x∈range (4+1),shortTerm J 0 4 x=num J/den J:=by
  apply (eq_div_iff (den_pos H).ne').2
  rw [mul_comm,mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clear4 H]
  unfold num factor0 factor1 factor2 factor3 factor4
    MellinOddKKFourthRadialChargeThreeObservationR0X0.numerator MellinOddKKFourthRadialChargeThreeObservationR0X1.numerator MellinOddKKFourthRadialChargeThreeObservationR0X2.numerator MellinOddKKFourthRadialChargeThreeObservationR0X3.numerator MellinOddKKFourthRadialChargeThreeObservationR0X4.numerator
  ring

#print axioms summed
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreeReadR0K2
