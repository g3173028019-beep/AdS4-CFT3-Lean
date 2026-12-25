import AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseData
/-!
# Actual finite inverse at charge 3, depth 6, r=0, k=2

The original overlapping denominators are cleared by one exact
contiguous product; each observed polynomial is previously verified.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeReadR0K2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKSixthRadialChargeThreeInverseData (obsNum shortTerm)
noncomputable section

def den (J:ℚ):ℚ:=(2*J + 2)*(2*J + 3)*(2*J + 4)*(2*J + 5)*(2*J + 6)*(2*J + 7)*(2*J + 8)*(2*J + 9)*(2*J + 10)*(2*J + 11)*(2*J + 12)*(2*J + 13)*(2*J + 14)
theorem den_pos {J:ℚ} (H:12≤J):0<den J:=by
  have J0:0<J:=by linarith
  unfold den;positivity

def factor0 (J:ℚ):ℚ:=16*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)
theorem clear0 {J:ℚ} (H:12≤J):
    den J*shortTerm J 0 8 0=
      (1:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X0.numerator J*factor0 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*0)-(8-1)=5 by decide]
  let z:ℚ:=2*(7/2+J-6)+0+(8-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 5≠0:=(positive Z _).ne'
  have E:den J=poch z 5*factor0 J:=by
    unfold den z factor0
    norm_num [poch]
    ring
  change den J*((1:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X0.numerator J/poch z 5)=_
  rw [E]
  calc
    _=factor0 J*(((1:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X0.numerator J/poch z 5)*poch z 5):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor1 (J:ℚ):ℚ:=32*(J + 1)*(J + 4)*(J + 5)*(J + 6)*(J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)
theorem clear1 {J:ℚ} (H:12≤J):
    den J*shortTerm J 0 8 1=
      (-8:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X1.numerator J*factor1 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*0)-(8-1)=5 by decide]
  let z:ℚ:=2*(7/2+J-6)+1+(8-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 5≠0:=(positive Z _).ne'
  have E:den J=poch z 5*factor1 J:=by
    unfold den z factor1
    norm_num [poch]
    ring
  change den J*((-8:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X1.numerator J/poch z 5)=_
  rw [E]
  calc
    _=factor1 J*(((-8:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X1.numerator J/poch z 5)*poch z 5):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor2 (J:ℚ):ℚ:=16*(J + 1)*(J + 5)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 9)*(2*J + 11)*(2*J + 13)
theorem clear2 {J:ℚ} (H:12≤J):
    den J*shortTerm J 0 8 2=
      (28:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X2.numerator J*factor2 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*0)-(8-1)=5 by decide]
  let z:ℚ:=2*(7/2+J-6)+2+(8-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 5≠0:=(positive Z _).ne'
  have E:den J=poch z 5*factor2 J:=by
    unfold den z factor2
    norm_num [poch]
    ring
  change den J*((28:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X2.numerator J/poch z 5)=_
  rw [E]
  calc
    _=factor2 J*(((28:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X2.numerator J/poch z 5)*poch z 5):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor3 (J:ℚ):ℚ:=32*(J + 1)*(J + 2)*(J + 5)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 11)*(2*J + 13)
theorem clear3 {J:ℚ} (H:12≤J):
    den J*shortTerm J 0 8 3=
      (-56:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X3.numerator J*factor3 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*0)-(8-1)=5 by decide]
  let z:ℚ:=2*(7/2+J-6)+3+(8-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 5≠0:=(positive Z _).ne'
  have E:den J=poch z 5*factor3 J:=by
    unfold den z factor3
    norm_num [poch]
    ring
  change den J*((-56:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X3.numerator J/poch z 5)=_
  rw [E]
  calc
    _=factor3 J*(((-56:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X3.numerator J/poch z 5)*poch z 5):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor4 (J:ℚ):ℚ:=16*(J + 1)*(J + 2)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 5)*(2*J + 11)*(2*J + 13)
theorem clear4 {J:ℚ} (H:12≤J):
    den J*shortTerm J 0 8 4=
      (70:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X4.numerator J*factor4 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*0)-(8-1)=5 by decide]
  let z:ℚ:=2*(7/2+J-6)+4+(8-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 5≠0:=(positive Z _).ne'
  have E:den J=poch z 5*factor4 J:=by
    unfold den z factor4
    norm_num [poch]
    ring
  change den J*((70:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X4.numerator J/poch z 5)=_
  rw [E]
  calc
    _=factor4 J*(((70:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X4.numerator J/poch z 5)*poch z 5):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor5 (J:ℚ):ℚ:=32*(J + 1)*(J + 2)*(J + 3)*(J + 6)*(J + 7)*(2*J + 3)*(2*J + 5)*(2*J + 13)
theorem clear5 {J:ℚ} (H:12≤J):
    den J*shortTerm J 0 8 5=
      (-56:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X5.numerator J*factor5 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*0)-(8-1)=5 by decide]
  let z:ℚ:=2*(7/2+J-6)+5+(8-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 5≠0:=(positive Z _).ne'
  have E:den J=poch z 5*factor5 J:=by
    unfold den z factor5
    norm_num [poch]
    ring
  change den J*((-56:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X5.numerator J/poch z 5)=_
  rw [E]
  calc
    _=factor5 J*(((-56:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X5.numerator J/poch z 5)*poch z 5):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor6 (J:ℚ):ℚ:=16*(J + 1)*(J + 2)*(J + 3)*(J + 7)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 13)
theorem clear6 {J:ℚ} (H:12≤J):
    den J*shortTerm J 0 8 6=
      (28:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X6.numerator J*factor6 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*0)-(8-1)=5 by decide]
  let z:ℚ:=2*(7/2+J-6)+6+(8-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 5≠0:=(positive Z _).ne'
  have E:den J=poch z 5*factor6 J:=by
    unfold den z factor6
    norm_num [poch]
    ring
  change den J*((28:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X6.numerator J/poch z 5)=_
  rw [E]
  calc
    _=factor6 J*(((28:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X6.numerator J/poch z 5)*poch z 5):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor7 (J:ℚ):ℚ:=32*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(J + 7)*(2*J + 3)*(2*J + 5)*(2*J + 7)
theorem clear7 {J:ℚ} (H:12≤J):
    den J*shortTerm J 0 8 7=
      (-8:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X7.numerator J*factor7 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*0)-(8-1)=5 by decide]
  let z:ℚ:=2*(7/2+J-6)+7+(8-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 5≠0:=(positive Z _).ne'
  have E:den J=poch z 5*factor7 J:=by
    unfold den z factor7
    norm_num [poch]
    ring
  change den J*((-8:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X7.numerator J/poch z 5)=_
  rw [E]
  calc
    _=factor7 J*(((-8:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X7.numerator J/poch z 5)*poch z 5):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor8 (J:ℚ):ℚ:=16*(J + 1)*(J + 2)*(J + 3)*(J + 4)*(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 9)
theorem clear8 {J:ℚ} (H:12≤J):
    den J*shortTerm J 0 8 8=
      (1:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X8.numerator J*factor8 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*0)-(8-1)=5 by decide]
  let z:ℚ:=2*(7/2+J-6)+8+(8-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 5≠0:=(positive Z _).ne'
  have E:den J=poch z 5*factor8 J:=by
    unfold den z factor8
    norm_num [poch]
    ring
  change den J*((1:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X8.numerator J/poch z 5)=_
  rw [E]
  calc
    _=factor8 J*(((1:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR0X8.numerator J/poch z 5)*poch z 5):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def num (J:ℚ):ℚ:=128*J*(J - 3)*(J - 2)*(J - 1)*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(J + 12)*(J + 13)*(2*J + 3)*(2*J + 5)*(2*J + 7)^2*(2*J + 9)^2*(2*J + 11)^2*(2*J + 13)^2*(2*J + 21)*(2*J + 23)/23455841409

theorem summed {J:ℚ} (H:12≤J):
    ∑x∈range (8+1),shortTerm J 0 8 x=num J/den J:=by
  apply (eq_div_iff (den_pos H).ne').2
  rw [mul_comm,mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clear4 H,clear5 H,clear6 H,clear7 H,clear8 H]
  unfold num factor0 factor1 factor2 factor3 factor4 factor5 factor6 factor7 factor8
    MellinOddKKSixthRadialChargeThreeObservationR0X0.numerator MellinOddKKSixthRadialChargeThreeObservationR0X1.numerator MellinOddKKSixthRadialChargeThreeObservationR0X2.numerator MellinOddKKSixthRadialChargeThreeObservationR0X3.numerator MellinOddKKSixthRadialChargeThreeObservationR0X4.numerator MellinOddKKSixthRadialChargeThreeObservationR0X5.numerator MellinOddKKSixthRadialChargeThreeObservationR0X6.numerator MellinOddKKSixthRadialChargeThreeObservationR0X7.numerator MellinOddKKSixthRadialChargeThreeObservationR0X8.numerator
  ring

#print axioms summed
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeReadR0K2
