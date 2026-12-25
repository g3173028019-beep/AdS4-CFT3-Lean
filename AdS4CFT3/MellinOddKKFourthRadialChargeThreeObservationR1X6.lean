import AdS4CFT3.MellinOddKKFourthRadialAngularForm
/-!
# Exact original fourth-depth charge-three observation r=1, x=6
The closed marker, true physical beta moments and falling spin
support are evaluated before the inverse denominator.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR1X6
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-320/710582301)*J^12 + (-1600/236860767)*J^11 + (45680/710582301)*J^10 + (37040/21532797)*J^9 + (149140/21532797)*J^8 + (-392980/6073353)*J^7 + (-484938475/710582301)*J^6 + (-424035185/236860767)*J^5 + (2770211305/710582301)*J^4 + (7998651365/236860767)*J^3 + (477912070/6073353)*J^2 + (2036193800/26317863)*J^1 + (71680000/2924207)*J^0)/(1)

theorem form_exact (J:ℕ):form (7/2) J 1 6=numerator J:=by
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
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+1) (2*u-2*1) (4-1) 6=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-4)+6) 6:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 1 6 H (by decide)
  dsimp only at E
  rw [form_exact] at E
  norm_num only [Nat.cast_ofNat] at E ⊢
  exact E

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR1X6
