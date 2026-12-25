import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Factored true marked-column coefficients at charge 3, depth 5, radial shell 0

Each independently derived fixed-charge coefficient of the original
marked profile is normalized once before reuse across all new
observations. This prevents repeated expansion of the same long
Newton polynomial and preserves the original support and weights.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR0
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (closedCoeff)
noncomputable section

def c0 (J:ℚ):ℚ:=(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)/135135
theorem eq0 (J:ℚ):closedCoeff (7/2) J 0 0=c0 J:=by
  unfold c0
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,
    MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c1 (J:ℚ):ℚ:=4*J*(J - 1)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(2*J + 13)/189189
theorem eq1 (J:ℚ):closedCoeff (7/2) J 0 1=c1 J:=by
  unfold c1
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,
    MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c2 (J:ℚ):ℚ:=4*J*(J - 1)*(2*J + 7)*(2*J + 9)*(2*J + 11)*(8*J^2 - 58*J - 69)/1702701
theorem eq2 (J:ℚ):closedCoeff (7/2) J 0 2=c2 J:=by
  unfold c2
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,
    MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c3 (J:ℚ):ℚ:=64*J*(J - 3)*(J - 2)*(J - 1)*(2*J + 7)*(2*J + 9)*(2*J^2 - 40*J - 81)/18729711
theorem eq3 (J:ℚ):closedCoeff (7/2) J 0 3=c3 J:=by
  unfold c3
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,
    MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c4 (J:ℚ):ℚ:=32*J*(J - 3)*(J - 2)*(J - 1)*(2*J + 7)*(8*J^4 - 488*J^3 + 3408*J^2 + 7012*J - 7203)/243486243
theorem eq4 (J:ℚ):closedCoeff (7/2) J 0 4=c4 J:=by
  unfold c4
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,
    MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c5 (J:ℚ):ℚ:=128*J*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(8*J^4 - 1440*J^3 + 25780*J^2 + 84600*J + 32067)/18261468225
theorem eq5 (J:ℚ):closedCoeff (7/2) J 0 5=c5 J:=by
  unfold c5
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,
    MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c6 (J:ℚ):ℚ:=-128*J*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(8*J^4 - 600*J^3 + 6880*J^2 - 5700*J - 16443)/3652293645
theorem eq6 (J:ℚ):closedCoeff (7/2) J 0 6=c6 J:=by
  unfold c6
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,
    MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c7 (J:ℚ):ℚ:=1024*J*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(2*J^2 - 64*J + 39)/3652293645
theorem eq7 (J:ℚ):closedCoeff (7/2) J 0 7=c7 J:=by
  unfold c7
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,
    MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c8 (J:ℚ):ℚ:=-256*J*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(8*J^2 - 166*J + 471)/3652293645
theorem eq8 (J:ℚ):closedCoeff (7/2) J 0 8=c8 J:=by
  unfold c8
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,
    MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c9 (J:ℚ):ℚ:=1024*J*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)/3652293645
theorem eq9 (J:ℚ):closedCoeff (7/2) J 0 9=c9 J:=by
  unfold c9
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,
    MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c10 (J:ℚ):ℚ:=-1024*J*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)/18261468225
theorem eq10 (J:ℚ):closedCoeff (7/2) J 0 10=c10 J:=by
  unfold c10
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,
    MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

#print axioms eq10
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR0
