import AdS4CFT3.MellinOddKKSixthRadialAngularForm
/-!
# Original marked-column coefficient bank at charge 3, depth 6, radial shell 3

The actual physical finite Newton markers at this new absolute
charge are evaluated exactly once for every coefficient. This
prevents repeating an identical high-degree marker inside each
physical angular observation.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR3
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (closedCoeff)
noncomputable section

def c0 (J:ℚ):ℚ:=(2*J + 1)*(2*J + 3)*(2*J + 5)/3315
theorem eq0 (J:ℚ):closedCoeff (7/2) J 3 0=c0 J:=by
  unfold c0
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c1 (J:ℚ):ℚ:=4*(J - 7)*(J - 6)*(2*J + 1)*(2*J + 3)/14365
theorem eq1 (J:ℚ):closedCoeff (7/2) J 3 1=c1 J:=by
  unfold c1
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c2 (J:ℚ):ℚ:=4*(J - 7)*(J - 6)*(2*J + 1)*(4*J^2 - 98*J + 243)/215475
theorem eq2 (J:ℚ):closedCoeff (7/2) J 3 2=c2 J:=by
  unfold c2
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c3 (J:ℚ):ℚ:=32*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(2*J^2 - 144*J + 169)/10989225
theorem eq3 (J:ℚ):closedCoeff (7/2) J 3 3=c3 J:=by
  unfold c3
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c4 (J:ℚ):ℚ:=-16*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(4*J^2 - 118*J + 423)/3663075
theorem eq4 (J:ℚ):closedCoeff (7/2) J 3 4=c4 J:=by
  unfold c4
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c5 (J:ℚ):ℚ:=64*(J - 11)*(J - 10)*(J - 9)*(J - 8)*(J - 7)*(J - 6)/3663075
theorem eq5 (J:ℚ):closedCoeff (7/2) J 3 5=c5 J:=by
  unfold c5
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c6 (J:ℚ):ℚ:=-64*(J - 11)*(J - 10)*(J - 9)*(J - 8)*(J - 7)*(J - 6)/10989225
theorem eq6 (J:ℚ):closedCoeff (7/2) J 3 6=c6 J:=by
  unfold c6
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

#print axioms eq6
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR3
