import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveCoeffBankR0
import AdS4CFT3.MellinOddKKFourthRadialAngularForm
/-!
# Exact original depth-4, charge-5 observation r=0, x=1

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR0X1
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((1792/479643053175)*J^16 + (14336/159881017725)*J^15 + (-1792/95928610635)*J^14 + (-141568/10658734515)*J^13 + (-20708576/479643053175)*J^12 + (125833792/159881017725)*J^11 + (285168688/95928610635)*J^10 + (-764820112/31976203545)*J^9 + (-37055743249/479643053175)*J^8 + (20362550236/53293672575)*J^7 + (17073956606/19185722127)*J^6 + (-96876893624/31976203545)*J^5 + (-8529796219/1973839725)*J^4 + (184246389796/17764557525)*J^3 + (7874466404/1184303835)*J^2 + (-285392464/26317863)*J^1)/(1)

theorem form_exact (J:ℕ):form (9/2) J 0 1=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fourth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 1 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 1 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 1 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 1 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 1 4=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 1 5=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 1 6=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 1 7=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 1 8=7*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)/329472:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq0,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq1,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq2,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq3,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq4,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq5,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq6,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq7,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq8]
  simp only [numerator,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c0,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c1,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c2,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c3,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c4,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c5,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c6,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c7,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c8]
  ring

theorem actual (u:ℕ) (H:4≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((9/2:ℚ)+0) (2*u-2*0) (4-0) 1=
      numerator (2*u:ℕ)/poch (2*(9/2+(2*u:ℕ)-4)+1) 8:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(9/2:ℚ)) u 0 1 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR0X1
