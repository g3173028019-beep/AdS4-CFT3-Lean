import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR1
import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=1, x=3

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X3
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((1792/479643053175)*J^16 + (-537344/479643053175)*J^14 + (-126208/159881017725)*J^13 + (11634848/95928610635)*J^12 + (12509632/159881017725)*J^11 + (-3063806992/479643053175)*J^10 + (-761776/372683025)*J^9 + (85190315759/479643053175)*J^8 + (-59334244/14534637975)*J^7 + (-113903271254/43603913925)*J^6 + (8339392792/14534637975)*J^5 + (1063223551751/53293672575)*J^4 + (-97191733372/17764557525)*J^3 + (-86370409244/1184303835)*J^2 + (1189128080/78953589)*J^1 + (283619840/2924207)*J^0)/(1)

theorem form_exact (J:ℕ):form (7/2) J 1 3=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 3 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 3 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 3 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 3 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 3 4=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 3 5=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 3 6=5*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 3 7=35*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 3 8=7*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(4*(J:ℚ)^2 + 44*(J:ℚ) + 501)/329472:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq0,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq1,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq2,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq3,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq4,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq5,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq6,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq7,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq8]
  simp only [numerator,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c0,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c1,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c2,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c3,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c4,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c5,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c6,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c7,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c8]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+1) (2*u-2*1) (5-1) 3=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+3) 8:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 1 3 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X3
