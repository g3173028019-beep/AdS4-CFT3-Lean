import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=0, x=4

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X4
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-1024/2611389956175)*J^20 + (-4096/522277991235)*J^19 + (7936/104455598247)*J^18 + (24320/9495963477)*J^17 + (97212032/18279729693225)*J^16 + (-868357888/3655945938645)*J^15 + (-987963488/731189187729)*J^14 + (6097399328/731189187729)*J^13 + (453475512604/6093243231075)*J^12 + (-385125279584/3655945938645)*J^11 + (-1366861933571/731189187729)*J^10 + (-256144677421/731189187729)*J^9 + (150206441018234/6093243231075)*J^8 + (4679362800418/243729729243)*J^7 + (-128150497596427/731189187729)*J^6 + (-11374982180533/81243243081)*J^5 + (437097089045236/677027025675)*J^4 + (4340298718916/19343629305)*J^3 + (-62568260288/61408347)*J^2 + (1235668800/2924207)*J^1)/(1)

theorem form_exact (J:ℕ):form (7/2) J 0 4=numerator J:=by
  unfold form numerator
  norm_num [MellinOddKKFifthRadialAngularForm.closedCoeff,MellinOddKKFifthRadialMarkedData.closedCoeff,
    MellinOddKKFifthRadialMarkedData.diffNum,MellinOddKKFourthRadialAngularForm.closedCoeff,MellinOddKKFourthRadialMarkedData.closedCoeff,
    MellinOddKKFourthRadialMarkedData.diffNum,MellinOddKKThirdRadialAngularForm.closedCoeff,
    MellinOddKKThirdRadialMarkedCoefficients.c0,MellinOddKKThirdRadialMarkedCoefficients.c1,
    MellinOddKKThirdRadialMarkedCoefficients.c2,MellinOddKKThirdRadialMarkedCoefficients.c3,
    MellinOddKKThirdRadialMarkedCoefficients.c4,MellinOddKKThirdRadialMarkedCoefficients.c5,
    MellinOddKKThirdRadialMarkedCoefficients.c6,MellinOddKKSecondRadialAngularForm.closedCoeff,
    MellinOddKKDirichletNodeFunctional.B,poch,sum_range_succ,prod_range_succ,Nat.choose,
    Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.factorial]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+0) (2*u-2*0) (5-0) 4=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+4) 10:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 0 4 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X4
