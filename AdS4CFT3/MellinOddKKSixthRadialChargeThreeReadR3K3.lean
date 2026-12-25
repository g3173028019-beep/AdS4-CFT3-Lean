import AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseData
/-!
# Actual finite inverse at charge 3, depth 6, r=3, k=3

The original overlapping denominators are cleared by one exact
contiguous product; each observed polynomial is previously verified.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeReadR3K3
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrimaryAngularNormalization (positive)
open MellinOddKKSixthRadialChargeThreeInverseData (obsNum shortTerm)
noncomputable section

def den (J:ℚ):ℚ:=2*J*(2*J + 1)*(2*J + 2)*(2*J + 3)*(2*J + 4)*(2*J + 5)*(2*J + 6)
theorem den_pos {J:ℚ} (H:12≤J):0<den J:=by
  have J0:0<J:=by linarith
  unfold den;positivity

def factor0 (J:ℚ):ℚ:=8*(J + 1)*(J + 2)*(J + 3)*(2*J + 1)*(2*J + 3)*(2*J + 5)
theorem clear0 {J:ℚ} (H:12≤J):
    den J*shortTerm J 3 6 0=
      (1:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X0.numerator J*factor0 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*3)-(6-1)=1 by decide]
  let z:ℚ:=2*(7/2+J-6)+0+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 1≠0:=(positive Z _).ne'
  have E:den J=poch z 1*factor0 J:=by
    unfold den z factor0
    norm_num [poch]
    ring
  change den J*((1:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X0.numerator J/poch z 1)=_
  rw [E]
  calc
    _=factor0 J*(((1:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X0.numerator J/poch z 1)*poch z 1):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor1 (J:ℚ):ℚ:=16*J*(J + 1)*(J + 2)*(J + 3)*(2*J + 3)*(2*J + 5)
theorem clear1 {J:ℚ} (H:12≤J):
    den J*shortTerm J 3 6 1=
      (-6:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X1.numerator J*factor1 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*3)-(6-1)=1 by decide]
  let z:ℚ:=2*(7/2+J-6)+1+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 1≠0:=(positive Z _).ne'
  have E:den J=poch z 1*factor1 J:=by
    unfold den z factor1
    norm_num [poch]
    ring
  change den J*((-6:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X1.numerator J/poch z 1)=_
  rw [E]
  calc
    _=factor1 J*(((-6:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X1.numerator J/poch z 1)*poch z 1):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor2 (J:ℚ):ℚ:=8*J*(J + 2)*(J + 3)*(2*J + 1)*(2*J + 3)*(2*J + 5)
theorem clear2 {J:ℚ} (H:12≤J):
    den J*shortTerm J 3 6 2=
      (15:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X2.numerator J*factor2 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*3)-(6-1)=1 by decide]
  let z:ℚ:=2*(7/2+J-6)+2+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 1≠0:=(positive Z _).ne'
  have E:den J=poch z 1*factor2 J:=by
    unfold den z factor2
    norm_num [poch]
    ring
  change den J*((15:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X2.numerator J/poch z 1)=_
  rw [E]
  calc
    _=factor2 J*(((15:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X2.numerator J/poch z 1)*poch z 1):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor3 (J:ℚ):ℚ:=16*J*(J + 1)*(J + 2)*(J + 3)*(2*J + 1)*(2*J + 5)
theorem clear3 {J:ℚ} (H:12≤J):
    den J*shortTerm J 3 6 3=
      (-20:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X3.numerator J*factor3 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*3)-(6-1)=1 by decide]
  let z:ℚ:=2*(7/2+J-6)+3+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 1≠0:=(positive Z _).ne'
  have E:den J=poch z 1*factor3 J:=by
    unfold den z factor3
    norm_num [poch]
    ring
  change den J*((-20:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X3.numerator J/poch z 1)=_
  rw [E]
  calc
    _=factor3 J*(((-20:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X3.numerator J/poch z 1)*poch z 1):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor4 (J:ℚ):ℚ:=8*J*(J + 1)*(J + 3)*(2*J + 1)*(2*J + 3)*(2*J + 5)
theorem clear4 {J:ℚ} (H:12≤J):
    den J*shortTerm J 3 6 4=
      (15:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X4.numerator J*factor4 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*3)-(6-1)=1 by decide]
  let z:ℚ:=2*(7/2+J-6)+4+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 1≠0:=(positive Z _).ne'
  have E:den J=poch z 1*factor4 J:=by
    unfold den z factor4
    norm_num [poch]
    ring
  change den J*((15:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X4.numerator J/poch z 1)=_
  rw [E]
  calc
    _=factor4 J*(((15:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X4.numerator J/poch z 1)*poch z 1):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor5 (J:ℚ):ℚ:=16*J*(J + 1)*(J + 2)*(J + 3)*(2*J + 1)*(2*J + 3)
theorem clear5 {J:ℚ} (H:12≤J):
    den J*shortTerm J 3 6 5=
      (-6:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X5.numerator J*factor5 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*3)-(6-1)=1 by decide]
  let z:ℚ:=2*(7/2+J-6)+5+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 1≠0:=(positive Z _).ne'
  have E:den J=poch z 1*factor5 J:=by
    unfold den z factor5
    norm_num [poch]
    ring
  change den J*((-6:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X5.numerator J/poch z 1)=_
  rw [E]
  calc
    _=factor5 J*(((-6:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X5.numerator J/poch z 1)*poch z 1):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def factor6 (J:ℚ):ℚ:=8*J*(J + 1)*(J + 2)*(2*J + 1)*(2*J + 3)*(2*J + 5)
theorem clear6 {J:ℚ} (H:12≤J):
    den J*shortTerm J 3 6 6=
      (1:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X6.numerator J*factor6 J:=by
  unfold shortTerm MellinOddKKRegularAngularInverse.shortTerm
  norm_num only [obsNum,Nat.cast_ofNat,Nat.choose,show (12-2*3)-(6-1)=1 by decide]
  let z:ℚ:=2*(7/2+J-6)+6+(6-1:ℕ)
  have Z:0<z:=by unfold z;push_cast;linarith
  have P:poch z 1≠0:=(positive Z _).ne'
  have E:den J=poch z 1*factor6 J:=by
    unfold den z factor6
    norm_num [poch]
    ring
  change den J*((1:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X6.numerator J/poch z 1)=_
  rw [E]
  calc
    _=factor6 J*(((1:ℚ)*MellinOddKKSixthRadialChargeThreeObservationR3X6.numerator J/poch z 1)*poch z 1):=by ring
    _=_:=by rw [div_mul_cancel₀ _ P];ring

def num (J:ℚ):ℚ:=16*(J + 6)*(J + 7)*(J + 8)*(J + 9)*(J + 10)*(J + 11)*(2*J + 1)^2*(2*J + 3)^2*(2*J + 5)^2/244205

theorem summed {J:ℚ} (H:12≤J):
    ∑x∈range (6+1),shortTerm J 3 6 x=num J/den J:=by
  apply (eq_div_iff (den_pos H).ne').2
  rw [mul_comm,mul_sum]
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  rw [clear0 H,clear1 H,clear2 H,clear3 H,clear4 H,clear5 H,clear6 H]
  unfold num factor0 factor1 factor2 factor3 factor4 factor5 factor6
    MellinOddKKSixthRadialChargeThreeObservationR3X0.numerator MellinOddKKSixthRadialChargeThreeObservationR3X1.numerator MellinOddKKSixthRadialChargeThreeObservationR3X2.numerator MellinOddKKSixthRadialChargeThreeObservationR3X3.numerator MellinOddKKSixthRadialChargeThreeObservationR3X4.numerator MellinOddKKSixthRadialChargeThreeObservationR3X5.numerator MellinOddKKSixthRadialChargeThreeObservationR3X6.numerator
  ring

#print axioms summed
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeReadR3K3
