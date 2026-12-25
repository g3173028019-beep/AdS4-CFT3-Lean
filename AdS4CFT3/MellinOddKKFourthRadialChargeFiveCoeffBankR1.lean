import AdS4CFT3.MellinOddKKFourthRadialAngularForm
/-!
# Factored true marked-column coefficients at charge 5, depth 4, radial shell 1

Each independently derived fixed-charge coefficient of the original
marked profile is normalized once before reuse across all new
observations. This prevents repeated expansion of the same long
Newton polynomial and preserves the original support and weights.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFiveCoeffBankR1
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (closedCoeff)
noncomputable section

def c0 (J:ℚ):ℚ:=(2*J + 7)*(2*J + 9)*(2*J + 11)/2145
theorem eq0 (J:ℚ):closedCoeff (9/2) J 1 0=c0 J:=by
  unfold c0
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c1 (J:ℚ):ℚ:=4*(J - 3)*(J - 2)*(2*J + 7)*(2*J + 9)/7865
theorem eq1 (J:ℚ):closedCoeff (9/2) J 1 1=c1 J:=by
  unfold c1
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c2 (J:ℚ):ℚ:=4*(J - 3)*(J - 2)*(2*J + 7)*(4*J^2 - 62*J - 37)/102245
theorem eq2 (J:ℚ):closedCoeff (9/2) J 1 2=c2 J:=by
  unfold c2
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c3 (J:ℚ):ℚ:=32*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(2*J^2 - 116*J - 231)/4601025
theorem eq3 (J:ℚ):closedCoeff (9/2) J 1 3=c3 J:=by
  unfold c3
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c4 (J:ℚ):ℚ:=-16*(J - 5)*(J - 4)*(J - 3)*(J - 2)*(4*J^2 - 82*J + 63)/1533675
theorem eq4 (J:ℚ):closedCoeff (9/2) J 1 4=c4 J:=by
  unfold c4
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c5 (J:ℚ):ℚ:=64*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)/1533675
theorem eq5 (J:ℚ):closedCoeff (9/2) J 1 5=c5 J:=by
  unfold c5
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

def c6 (J:ℚ):ℚ:=-64*(J - 7)*(J - 6)*(J - 5)*(J - 4)*(J - 3)*(J - 2)/4601025
theorem eq6 (J:ℚ):closedCoeff (9/2) J 1 6=c6 J:=by
  unfold c6
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,
    MellinOddKKFourthRadialMarkedData.closedCoeff,MellinOddKKFourthRadialMarkedData.diffNum,
    MellinOddKKThirdRadialAngularForm.closedCoeff,MellinOddKKThirdRadialMarkedCoefficients.c0,
    MellinOddKKThirdRadialMarkedCoefficients.c1,MellinOddKKThirdRadialMarkedCoefficients.c2,
    MellinOddKKThirdRadialMarkedCoefficients.c3,MellinOddKKThirdRadialMarkedCoefficients.c4,
    MellinOddKKThirdRadialMarkedCoefficients.c5,MellinOddKKThirdRadialMarkedCoefficients.c6,
    MellinOddKKSecondRadialAngularForm.closedCoeff,poch,prod_range_succ,Nat.factorial]
  ring

#print axioms eq6
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFiveCoeffBankR1
