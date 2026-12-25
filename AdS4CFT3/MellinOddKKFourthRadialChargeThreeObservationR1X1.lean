import AdS4CFT3.MellinOddKKFourthRadialAngularForm
/-!
# Exact original fourth-depth charge-three observation r=1, x=1
The closed marker, true physical beta moments and falling spin
support are evaluated before the inverse denominator.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR1X1
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-320/710582301)*J^12 + (3920/54660177)*J^10 + (-240/2924207)*J^9 + (-955540/236860767)*J^8 + (24840/2924207)*J^7 + (63903215/710582301)*J^6 + (-739935/2924207)*J^5 + (-428328635/710582301)*J^4 + (5299835/2924207)*J^3 + (114325600/78953589)*J^2 + (-9687500/2924207)*J^1 + (-1190000/674817)*J^0)/(1)

theorem form_exact (J:ℕ):form (7/2) J 1 1=numerator J:=by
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
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+1) (2*u-2*1) (4-1) 1=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-4)+1) 6:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 1 1 H (by decide)
  dsimp only at E
  rw [form_exact] at E
  norm_num only [Nat.cast_ofNat] at E ⊢
  exact E

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeThreeObservationR1X1
