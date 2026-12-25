import AdS4CFT3.MellinOddKKFourthRadialAngularForm
/-!
# Exact original fourth-depth charge-three observation r=2, x=4
The closed marker, true physical beta moments and falling spin
support are evaluated before the inverse denominator.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR2X4
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((48/2924207)*J^8 + (-648/265837)*J^6 + (-20568/2924207)*J^5 + (199839/2924207)*J^4 + (906318/2924207)*J^3 + (794205/2924207)*J^2 + (-865674/2924207)*J^1 + (-1114560/2924207)*J^0)/(1)

theorem form_exact (J:ℕ):form (7/2) J 2 4=numerator J:=by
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
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+2) (2*u-2*2) (4-2) 4=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-4)+4) 4:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 2 4 H (by decide)
  dsimp only at E
  rw [form_exact] at E
  norm_num only [Nat.cast_ofNat] at E ⊢
  exact E

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR2X4
