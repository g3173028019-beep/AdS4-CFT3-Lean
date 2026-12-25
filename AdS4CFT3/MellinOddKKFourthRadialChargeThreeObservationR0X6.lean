import AdS4CFT3.MellinOddKKFourthRadialAngularForm
/-!
# Exact original fourth-depth charge-three observation r=0, x=6
The closed marker, true physical beta moments and falling spin
support are evaluated before the inverse denominator.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR0X6
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((1280/34818532749)*J^16 + (40960/34818532749)*J^15 + (1660160/243729729243)*J^14 + (-45720320/243729729243)*J^13 + (-796651360/243729729243)*J^12 + (-3326486720/243729729243)*J^11 + (2375210960/22157248113)*J^10 + (26387933360/18748440711)*J^9 + (1280047429915/243729729243)*J^8 + (-559427207620/243729729243)*J^7 + (-5021990650/64598391)*J^6 + (-54786793590400/243729729243)*J^5 + (-12892617280255/81243243081)*J^4 + (7504537310180/27081081027)*J^3 + (12448351540/39078039)*J^2 + (-23497680/169169)*J^1)/(1)

theorem form_exact (J:ℕ):form (7/2) J 0 6=numerator J:=by
  unfold form numerator
  norm_num [MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,
    MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,
    MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,
    MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,
    MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,
    MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,
    MellinOddKKDirichletNodeFunctional.B,poch,sum_range_succ,prod_range_succ,Nat.choose,
    Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.factorial]
  all_goals ring

theorem actual (u:ℕ) (H:4≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+0) (2*u-2*0) (4-0) 6=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-4)+6) 8:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 0 6 H (by decide)
  dsimp only at E
  rw [form_exact] at E
  norm_num only [Nat.cast_ofNat] at E ⊢
  exact E

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR0X6
