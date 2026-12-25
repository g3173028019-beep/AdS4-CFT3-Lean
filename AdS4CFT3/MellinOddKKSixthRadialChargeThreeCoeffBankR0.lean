import AdS4CFT3.MellinOddKKSixthRadialAngularForm
/-!
# Original marked-column coefficient bank at charge 3, depth 6, radial shell 0

The actual physical finite Newton markers at this new absolute
charge are evaluated exactly once for every coefficient. This
prevents repeating an identical high-degree marker inside each
physical angular observation.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR0
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (closedCoeff)
noncomputable section

def c0 (J:ℚ):ℚ:=(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)*(2*J + 17)/2297295
theorem eq0 (J:ℚ):closedCoeff (7/2) J 0 0=c0 J:=by
  unfold c0
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c1 (J:ℚ):ℚ:=8*J*(J - 1)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)/5360355
theorem eq1 (J:ℚ):closedCoeff (7/2) J 0 1=c1 J:=by
  unfold c1
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c2 (J:ℚ):ℚ:=8*J*(J - 1)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(10*J^2 - 68*J - 75)/48243195
theorem eq2 (J:ℚ):closedCoeff (7/2) J 0 2=c2 J:=by
  unfold c2
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c3 (J:ℚ):ℚ:=32*J*(J - 3)*(J - 2)*(J - 1)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(8*J^2 - 138*J - 269)/318405087
theorem eq3 (J:ℚ):closedCoeff (7/2) J 0 3=c3 J:=by
  unfold c3
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c4 (J:ℚ):ℚ:=16*J*(J - 3)*(J - 2)*(J - 1)*(2*J + 7)*(2*J + 9)*(16*J^4 - 768*J^3 + 4892*J^2 + 8928*J - 11871)/1379755377
theorem eq4 (J:ℚ):closedCoeff (7/2) J 0 4=c4 J:=by
  unfold c4
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c5 (J:ℚ):ℚ:=256*J*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(2*J + 7)*(8*J^4 - 840*J^3 + 11680*J^2 + 35700*J + 7317)/103481653275
theorem eq5 (J:ℚ):closedCoeff (7/2) J 0 5=c5 J:=by
  unfold c5
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c6 (J:ℚ):ℚ:=256*J*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(16*J^6 - 4896*J^5 + 217120*J^4 - 1721760*J^3 - 2895266*J^2 + 11429916*J + 11378745)/5277564317025
theorem eq6 (J:ℚ):closedCoeff (7/2) J 0 6=c6 J:=by
  unfold c6
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c7 (J:ℚ):ℚ:=-1024*J*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(8*J^4 - 984*J^3 + 18592*J^2 + 5244*J - 27675)/1759188105675
theorem eq7 (J:ℚ):closedCoeff (7/2) J 0 7=c7 J:=by
  unfold c7
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c8 (J:ℚ):ℚ:=256*J*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(16*J^4 - 1152*J^3 + 16988*J^2 - 52752*J + 5697)/351837621135
theorem eq8 (J:ℚ):closedCoeff (7/2) J 0 8=c8 J:=by
  unfold c8
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c9 (J:ℚ):ℚ:=-2048*J*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(8*J^2 - 270*J + 523)/1055512863405
theorem eq9 (J:ℚ):closedCoeff (7/2) J 0 9=c9 J:=by
  unfold c9
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c10 (J:ℚ):ℚ:=2048*J*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(10*J^2 - 244*J + 981)/1759188105675
theorem eq10 (J:ℚ):closedCoeff (7/2) J 0 10=c10 J:=by
  unfold c10
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c11 (J:ℚ):ℚ:=-8192*J*(J - 11)*(J - 10)*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)/1759188105675
theorem eq11 (J:ℚ):closedCoeff (7/2) J 0 11=c11 J:=by
  unfold c11
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

def c12 (J:ℚ):ℚ:=4096*J*(J - 11)*(J - 10)*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)/5277564317025
theorem eq12 (J:ℚ):closedCoeff (7/2) J 0 12=c12 J:=by
  unfold c12
  norm_num [MellinOddKKSixthRadialAngularForm.closedCoeff,MellinOddKKSixthRadialMarkedData.closedCoeff,MellinOddKKSixthRadialMarkedData.diffNum,MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial] <;> ring

#print axioms eq12
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR0
