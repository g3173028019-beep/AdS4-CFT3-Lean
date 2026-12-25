import AdS4CFT3.MellinOddKKFourthRadialAngularForm
/-!
# Factored true marked-column coefficients at charge 5, depth 4, radial shell 0

Each independently derived fixed-charge coefficient of the original
marked profile is normalized once before reuse across all new
observations. This prevents repeated expansion of the same long
Newton polynomial and preserves the original support and weights.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFiveCoeffBankR0
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (closedCoeff)
noncomputable section

def c0 (J:ℚ):ℚ:=(2*J + 9)*(2*J + 11)*(2*J + 13)*(2*J + 15)/19305
theorem eq0 (J:ℚ):closedCoeff (9/2) J 0 0=c0 J:=by
  unfold c0
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c1 (J:ℚ):ℚ:=16*J*(J - 1)*(2*J + 9)*(2*J + 11)*(2*J + 13)/173745
theorem eq1 (J:ℚ):closedCoeff (9/2) J 0 1=c1 J:=by
  unfold c1
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c2 (J:ℚ):ℚ:=16*J*(J - 1)*(2*J + 9)*(2*J + 11)*(6*J^2 - 52*J - 107)/1911195
theorem eq2 (J:ℚ):closedCoeff (9/2) J 0 2=c2 J:=by
  unfold c2
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c3 (J:ℚ):ℚ:=64*J*(J - 3)*(J - 2)*(J - 1)*(2*J + 9)*(4*J^2 - 114*J - 349)/24845535
theorem eq3 (J:ℚ):closedCoeff (9/2) J 0 3=c3 J:=by
  unfold c3
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c4 (J:ℚ):ℚ:=32*J*(J - 3)*(J - 2)*(J - 1)*(8*J^4 - 896*J^3 + 7012*J^2 + 33056*J - 165)/372683025
theorem eq4 (J:ℚ):closedCoeff (9/2) J 0 4=c4 J:=by
  unfold c4
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c5 (J:ℚ):ℚ:=-256*J*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(4*J^2 - 142*J - 237)/372683025
theorem eq5 (J:ℚ):closedCoeff (9/2) J 0 5=c5 J:=by
  unfold c5
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c6 (J:ℚ):ℚ:=256*J*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)*(2*J^2 - 36*J + 39)/124227675
theorem eq6 (J:ℚ):closedCoeff (9/2) J 0 6=c6 J:=by
  unfold c6
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c7 (J:ℚ):ℚ:=-1024*J*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)/372683025
theorem eq7 (J:ℚ):closedCoeff (9/2) J 0 7=c7 J:=by
  unfold c7
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c8 (J:ℚ):ℚ:=256*J*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(J - 1)/372683025
theorem eq8 (J:ℚ):closedCoeff (9/2) J 0 8=c8 J:=by
  unfold c8
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

#print axioms eq8
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFiveCoeffBankR0
