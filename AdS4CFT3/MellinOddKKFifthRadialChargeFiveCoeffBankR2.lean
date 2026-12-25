import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Original marked-column coefficient bank at charge 5, depth 5, radial shell 2

The actual physical finite Newton markers at this new absolute
charge are evaluated exactly once for every coefficient. This
prevents repeating an identical high-degree marker inside each
physical angular observation.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveCoeffBankR2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (closedCoeff)
noncomputable section

def c0 (J:ℚ):ℚ:=(2*J + 5)*(2*J + 7)*(2*J + 9)/3315
theorem eq0 (J:ℚ):closedCoeff (9/2) J 2 0=c0 J:=by
  unfold c0
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c1 (J:ℚ):ℚ:=4*(J - 5)*(J - 4)*(2*J + 5)*(2*J + 7)/14365
theorem eq1 (J:ℚ):closedCoeff (9/2) J 2 1=c1 J:=by
  unfold c1
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c2 (J:ℚ):ℚ:=4*(J - 5)*(J - 4)*(2*J + 5)*(4*J^2 - 82*J + 63)/215475
theorem eq2 (J:ℚ):closedCoeff (9/2) J 2 2=c2 J:=by
  unfold c2
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c3 (J:ℚ):ℚ:=32*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(2*J^2 - 136*J - 111)/10989225
theorem eq3 (J:ℚ):closedCoeff (9/2) J 2 3=c3 J:=by
  unfold c3
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c4 (J:ℚ):ℚ:=-16*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(4*J^2 - 102*J + 203)/3663075
theorem eq4 (J:ℚ):closedCoeff (9/2) J 2 4=c4 J:=by
  unfold c4
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c5 (J:ℚ):ℚ:=64*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)/3663075
theorem eq5 (J:ℚ):closedCoeff (9/2) J 2 5=c5 J:=by
  unfold c5
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c6 (J:ℚ):ℚ:=-64*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)/10989225
theorem eq6 (J:ℚ):closedCoeff (9/2) J 2 6=c6 J:=by
  unfold c6
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

#print axioms eq6
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveCoeffBankR2
