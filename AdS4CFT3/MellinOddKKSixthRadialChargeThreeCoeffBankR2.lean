import AdS4CFT3.MellinOddKKSixthRadialAngularForm
/-!
# Original marked-column coefficient bank at charge 3, depth 6, radial shell 2

The actual physical finite Newton markers at this new absolute
charge are evaluated exactly once for every coefficient. This
prevents repeating an identical high-degree marker inside each
physical angular observation.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (closedCoeff)
noncomputable section

def c0 (J:ℚ):ℚ:=(2*J + 3)*(2*J + 5)*(2*J + 7)*(2*J + 9)/36465
theorem eq0 (J:ℚ):closedCoeff (7/2) J 2 0=c0 J:=by
  unfold c0
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c1 (J:ℚ):ℚ:=16*(J - 5)*(J - 4)*(2*J + 3)*(2*J + 5)*(2*J + 7)/401115
theorem eq1 (J:ℚ):closedCoeff (7/2) J 2 1=c1 J:=by
  unfold c1
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c2 (J:ℚ):ℚ:=16*(J - 5)*(J - 4)*(2*J + 3)*(2*J + 5)*(6*J^2 - 104*J + 161)/5214495
theorem eq2 (J:ℚ):closedCoeff (7/2) J 2 2=c2 J:=by
  unfold c2
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c3 (J:ℚ):ℚ:=64*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(2*J + 3)*(4*J^2 - 158*J + 63)/78217425
theorem eq3 (J:ℚ):closedCoeff (7/2) J 2 3=c3 J:=by
  unfold c3
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c4 (J:ℚ):ℚ:=32*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(8*J^4 - 1120*J^3 + 20020*J^2 - 52760*J - 13293)/1329696225
theorem eq4 (J:ℚ):closedCoeff (7/2) J 2 4=c4 J:=by
  unfold c4
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c5 (J:ℚ):ℚ:=-256*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(4*J^2 - 186*J + 287)/1329696225
theorem eq5 (J:ℚ):closedCoeff (7/2) J 2 5=c5 J:=by
  unfold c5
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c6 (J:ℚ):ℚ:=256*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(6*J^2 - 160*J + 609)/1329696225
theorem eq6 (J:ℚ):closedCoeff (7/2) J 2 6=c6 J:=by
  unfold c6
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c7 (J:ℚ):ℚ:=-1024*(J - 11)*(J - 10)*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)/1329696225
theorem eq7 (J:ℚ):closedCoeff (7/2) J 2 7=c7 J:=by
  unfold c7
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c8 (J:ℚ):ℚ:=256*(J - 11)*(J - 10)*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)/1329696225
theorem eq8 (J:ℚ):closedCoeff (7/2) J 2 8=c8 J:=by
  unfold c8
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

#print axioms eq8
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR2
