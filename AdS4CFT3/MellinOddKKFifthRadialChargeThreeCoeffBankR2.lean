import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Factored true marked-column coefficients at charge 3, depth 5, radial shell 2

Each independently derived fixed-charge coefficient of the original
marked profile is normalized once before reuse across all new
observations. This prevents repeated expansion of the same long
Newton polynomial and preserves the original support and weights.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (closedCoeff)
noncomputable section

def c0 (J:ℚ):ℚ:=(2*J + 3)*(2*J + 5)*(2*J + 7)/2145
theorem eq0 (J:ℚ):closedCoeff (7/2) J 2 0=c0 J:=by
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

def c1 (J:ℚ):ℚ:=4*(J - 5)*(J - 4)*(2*J + 3)*(2*J + 5)/7865
theorem eq1 (J:ℚ):closedCoeff (7/2) J 2 1=c1 J:=by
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

def c2 (J:ℚ):ℚ:=4*(J - 5)*(J - 4)*(2*J + 3)*(4*J^2 - 78*J + 103)/102245
theorem eq2 (J:ℚ):closedCoeff (7/2) J 2 2=c2 J:=by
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

def c3 (J:ℚ):ℚ:=32*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(2*J^2 - 124*J + 9)/4601025
theorem eq3 (J:ℚ):closedCoeff (7/2) J 2 3=c3 J:=by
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

def c4 (J:ℚ):ℚ:=-16*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(4*J^2 - 98*J + 243)/1533675
theorem eq4 (J:ℚ):closedCoeff (7/2) J 2 4=c4 J:=by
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

def c5 (J:ℚ):ℚ:=64*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)/1533675
theorem eq5 (J:ℚ):closedCoeff (7/2) J 2 5=c5 J:=by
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

def c6 (J:ℚ):ℚ:=-64*(J - 9)*(J - 8)*(J - 7)*(J - 6)*(J - 5)*(J - 4)/4601025
theorem eq6 (J:ℚ):closedCoeff (7/2) J 2 6=c6 J:=by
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

#print axioms eq6
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR2
