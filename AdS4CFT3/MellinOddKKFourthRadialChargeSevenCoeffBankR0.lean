import AdS4CFT3.MellinOddKKFourthRadialAngularForm
/-!
# Original marked-column coefficient bank at charge 7, depth 4, radial shell 0

The actual physical finite Newton markers at this new absolute
charge are evaluated exactly once for every coefficient. This
prevents repeating an identical high-degree marker inside each
physical angular observation.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenCoeffBankR0
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (closedCoeff)
noncomputable section

def c0 (J:ℚ):ℚ:=(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)/36465
theorem eq0 (J:ℚ):closedCoeff (11/2) J 0 0=c0 J:=by
  unfold c0
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c1 (J:ℚ):ℚ:=16*J*(J - 1)*(2*J + 11)*(2*J + 13)*(2*J + 15)/401115
theorem eq1 (J:ℚ):closedCoeff (11/2) J 0 1=c1 J:=by
  unfold c1
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c2 (J:ℚ):ℚ:=16*J*(J - 1)*(2*J + 11)*(2*J + 13)*(6*J^2 - 56*J - 159)/5214495
theorem eq2 (J:ℚ):closedCoeff (11/2) J 0 2=c2 J:=by
  unfold c2
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c3 (J:ℚ):ℚ:=64*J*(J - 3)*(J - 2)*(J - 1)*(2*J + 11)*(4*J^2 - 126*J - 505)/78217425
theorem eq3 (J:ℚ):closedCoeff (11/2) J 0 3=c3 J:=by
  unfold c3
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c4 (J:ℚ):ℚ:=32*J*(J - 3)*(J - 2)*(J - 1)*(8*J^4 - 992*J^3 + 7348*J^2 + 55688*J + 26355)/1329696225
theorem eq4 (J:ℚ):closedCoeff (11/2) J 0 4=c4 J:=by
  unfold c4
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c5 (J:ℚ):ℚ:=-256*J*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(4*J^2 - 154*J - 393)/1329696225
theorem eq5 (J:ℚ):closedCoeff (11/2) J 0 5=c5 J:=by
  unfold c5
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c6 (J:ℚ):ℚ:=256*J*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(6*J^2 - 112*J + 65)/1329696225
theorem eq6 (J:ℚ):closedCoeff (11/2) J 0 6=c6 J:=by
  unfold c6
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c7 (J:ℚ):ℚ:=-1024*J*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)/1329696225
theorem eq7 (J:ℚ):closedCoeff (11/2) J 0 7=c7 J:=by
  unfold c7
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c8 (J:ℚ):ℚ:=256*J*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)/1329696225
theorem eq8 (J:ℚ):closedCoeff (11/2) J 0 8=c8 J:=by
  unfold c8
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

#print axioms eq8
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenCoeffBankR0
