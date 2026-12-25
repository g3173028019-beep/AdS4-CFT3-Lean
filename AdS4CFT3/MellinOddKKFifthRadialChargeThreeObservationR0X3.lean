import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=0, x=3

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X3
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-1024/2611389956175)*J^20 + (-1024/174092663745)*J^19 + (10496/104455598247)*J^18 + (5888/3165321159)*J^17 + (-16810624/2611389956175)*J^16 + (-2332544/11606177583)*J^15 + (-422624/104455598247)*J^14 + (2501600/236860767)*J^13 + (36815775916/2611389956175)*J^12 + (-53226569876/174092663745)*J^11 + (-57932607515/104455598247)*J^10 + (66610777/13026013)*J^9 + (8215109012212/870463318725)*J^8 + (-8652970266722/174092663745)*J^7 + (-912965655743/11606177583)*J^6 + (1044400292009/3868725861)*J^5 + (9753380050066/32239382175)*J^4 + (-17068837508/23618595)*J^3 + (-1182293720/2924207)*J^2 + (1956759840/2924207)*J^1)/(1)

theorem form_exact (J:ℕ):form (7/2) J 0 3=numerator J:=by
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
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+0) (2*u-2*0) (5-0) 3=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+3) 10:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 0 3 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR0X3
