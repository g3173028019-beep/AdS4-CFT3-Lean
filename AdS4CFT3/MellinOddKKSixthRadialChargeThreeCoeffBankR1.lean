import AdS4CFT3.MellinOddKKSixthRadialAngularForm
/-!
# Original marked-column coefficient bank at charge 3, depth 6, radial shell 1

The actual physical finite Newton markers at this new absolute
charge are evaluated exactly once for every coefficient. This
prevents repeating an identical high-degree marker inside each
physical angular observation.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR1
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (closedCoeff)
noncomputable section

def c0 (J:ℚ):ℚ:=(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)/328185
theorem eq0 (J:ℚ):closedCoeff (7/2) J 1 0=c0 J:=by
  unfold c0
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c1 (J:ℚ):ℚ:=4*(J - 3)*(J - 2)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(2*J + 11)/590733
theorem eq1 (J:ℚ):closedCoeff (7/2) J 1 1=c1 J:=by
  unfold c1
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c2 (J:ℚ):ℚ:=4*(J - 3)*(J - 2)*(2*J + 5)*(2*J + 7)*(2*J + 9)*(8*J^2 - 94*J + 39)/6498063
theorem eq2 (J:ℚ):closedCoeff (7/2) J 1 2=c2 J:=by
  unfold c2
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c3 (J:ℚ):ℚ:=64*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(2*J + 5)*(2*J + 7)*(2*J^2 - 52*J - 33)/84474819
theorem eq3 (J:ℚ):closedCoeff (7/2) J 1 3=c3 J:=by
  unfold c3
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c4 (J:ℚ):ℚ:=32*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(2*J + 5)*(8*J^4 - 600*J^3 + 6880*J^2 - 5700*J - 16443)/1267122285
theorem eq4 (J:ℚ):closedCoeff (7/2) J 1 4=c4 J:=by
  unfold c4
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c5 (J:ℚ):ℚ:=128*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(8*J^4 - 1664*J^3 + 39332*J^2 + 24624*J - 47565)/107705394225
theorem eq5 (J:ℚ):closedCoeff (7/2) J 1 5=c5 J:=by
  unfold c5
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c6 (J:ℚ):ℚ:=-128*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(8*J^4 - 712*J^3 + 11248*J^2 - 32972*J - 1155)/21541078845
theorem eq6 (J:ℚ):closedCoeff (7/2) J 1 6=c6 J:=by
  unfold c6
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c7 (J:ℚ):ℚ:=1024*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(2*J^2 - 76*J + 135)/21541078845
theorem eq7 (J:ℚ):closedCoeff (7/2) J 1 7=c7 J:=by
  unfold c7
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c8 (J:ℚ):ℚ:=-256*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(8*J^2 - 202*J + 795)/21541078845
theorem eq8 (J:ℚ):closedCoeff (7/2) J 1 8=c8 J:=by
  unfold c8
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c9 (J:ℚ):ℚ:=1024*(J - 11)*(J - 10)*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)/21541078845
theorem eq9 (J:ℚ):closedCoeff (7/2) J 1 9=c9 J:=by
  unfold c9
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c10 (J:ℚ):ℚ:=-1024*(J - 11)*(J - 10)*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)/107705394225
theorem eq10 (J:ℚ):closedCoeff (7/2) J 1 10=c10 J:=by
  unfold c10
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

#print axioms eq10
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR1
