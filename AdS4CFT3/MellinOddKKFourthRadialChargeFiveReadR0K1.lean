import AdS4CFT3.MellinOddKKFourthRadialChargeFiveInverseData
/-!
# Actual finite inverse at charge 5, depth 4, r=0, k=1

The original overlapping denominators are cleared by one exact
contiguous product; each observed polynomial is previously verified.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFiveReadR0K1
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKFourthRadialChargeFiveInverseData (obsNum shortTerm)
noncomputable section

def den (J:ℚ):ℚ:=(2*J + 6)*(2*J + 7)*(2*J + 8)*(2*J + 9)*(2*J + 10)*(2*J + 11)*(2*J + 12)*(2*J + 13)*(2*J + 14)
theorem den_pos {J:ℚ} (H:8≤J):0<den J:=by unfold den;positivity

def factor0 (J:ℚ):ℚ:=8*(J + 5)*(J + 6)*(J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)
theorem clear0 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 6 0=
      (1:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X0.numerator J*factor0 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(6-1)=3 by decide]
  let z:ℚ:=2*(9/2+J-4)+0+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor0 J:=by
    unfold den z factor0
    norm_num [poch]
    ring
  change den J*((1:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X0.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor0 J*(((1:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X0.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor1 (J:ℚ):ℚ:=16*(J + 3)*(J + 5)*(J + 6)*(J + 7)*(2*J + 11)*(2*J + 13)
theorem clear1 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 6 1=
      (-6:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X1.numerator J*factor1 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(6-1)=3 by decide]
  let z:ℚ:=2*(9/2+J-4)+1+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor1 J:=by
    unfold den z factor1
    norm_num [poch]
    ring
  change den J*((-6:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X1.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor1 J*(((-6:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X1.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor2 (J:ℚ):ℚ:=8*(J + 3)*(J + 6)*(J + 7)*(2*J + 7)*(2*J + 11)*(2*J + 13)
theorem clear2 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 6 2=
      (15:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X2.numerator J*factor2 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(6-1)=3 by decide]
  let z:ℚ:=2*(9/2+J-4)+2+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor2 J:=by
    unfold den z factor2
    norm_num [poch]
    ring
  change den J*((15:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X2.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor2 J*(((15:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X2.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor3 (J:ℚ):ℚ:=16*(J + 3)*(J + 4)*(J + 6)*(J + 7)*(2*J + 7)*(2*J + 13)
theorem clear3 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 6 3=
      (-20:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X3.numerator J*factor3 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(6-1)=3 by decide]
  let z:ℚ:=2*(9/2+J-4)+3+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor3 J:=by
    unfold den z factor3
    norm_num [poch]
    ring
  change den J*((-20:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X3.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor3 J*(((-20:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X3.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor4 (J:ℚ):ℚ:=8*(J + 3)*(J + 4)*(J + 7)*(2*J + 7)*(2*J + 9)*(2*J + 13)
theorem clear4 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 6 4=
      (15:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X4.numerator J*factor4 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(6-1)=3 by decide]
  let z:ℚ:=2*(9/2+J-4)+4+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor4 J:=by
    unfold den z factor4
    norm_num [poch]
    ring
  change den J*((15:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X4.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor4 J*(((15:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X4.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor5 (J:ℚ):ℚ:=16*(J + 3)*(J + 4)*(J + 5)*(J + 7)*(2*J + 7)*(2*J + 9)
theorem clear5 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 6 5=
      (-6:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X5.numerator J*factor5 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(6-1)=3 by decide]
  let z:ℚ:=2*(9/2+J-4)+5+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor5 J:=by
    unfold den z factor5
    norm_num [poch]
    ring
  change den J*((-6:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X5.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor5 J*(((-6:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X5.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor6 (J:ℚ):ℚ:=8*(J + 3)*(J + 4)*(J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 11)
theorem clear6 {J:ℚ} (H:8≤J):
    den J*shortTerm J 0 6 6=
      (1:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X6.numerator J*factor6 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (8-2*0)-(6-1)=3 by decide]
  let z:ℚ:=2*(9/2+J-4)+6+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 3≠0:=(positive Z _).ne'
  have E:den J=poch z 3*factor6 J:=by
    unfold den z factor6
    norm_num [poch]
    ring
  change den J*((1:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X6.numerator J/poch z 3)=_
  rw [E]
  calc
    _=factor6 J*(((1:ℚ)*MellinOddKKFourthRadialChargeFiveObservationR0X6.numerator J/poch z 3)*poch z 3):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def num (J:ℚ):ℚ:=-64*J*(J - 1)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 7)*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)^2*(2*J + 23)/74536605

theorem summed {J:ℚ} (H:8≤J):
    ∑x∈range (6+1),shortTerm J 0 6 x=num J/den J:=by
  apply (eq_div_iff (den_pos H).ne').2
  rw [mul_comm,mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clear4 H,clear5 H,clear6 H]
  unfold num factor0 factor1 factor2 factor3 factor4 factor5 factor6
    MellinOddKKFourthRadialChargeFiveObservationR0X0.numerator MellinOddKKFourthRadialChargeFiveObservationR0X1.numerator MellinOddKKFourthRadialChargeFiveObservationR0X2.numerator MellinOddKKFourthRadialChargeFiveObservationR0X3.numerator MellinOddKKFourthRadialChargeFiveObservationR0X4.numerator MellinOddKKFourthRadialChargeFiveObservationR0X5.numerator MellinOddKKFourthRadialChargeFiveObservationR0X6.numerator
  ring

#print axioms summed
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFiveReadR0K1
