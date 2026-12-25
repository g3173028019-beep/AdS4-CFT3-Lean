import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR1
import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=1, x=5

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X5
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((1792/479643053175)*J^16 + (14336/479643053175)*J^15 + (-17152/14534637975)*J^14 + (-247040/19185722127)*J^13 + (41056544/479643053175)*J^12 + (17254208/12298539825)*J^11 + (238448/479643053175)*J^10 + (-5078541232/95928610635)*J^9 + (-5825625001/53293672575)*J^8 + (2830946836/3354147225)*J^7 + (1254026985382/479643053175)*J^6 + (-36949480528/6395240709)*J^5 + (-1220032236353/53293672575)*J^4 + (88195564484/5921519175)*J^3 + (469315241156/5921519175)*J^2 + (-13096048/1329185)*J^1 + (-259309568/2924207)*J^0)/(1)

theorem form_exact (J:ℕ):form (7/2) J 1 5=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 5 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 5 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 5 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 5 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 5 4=5*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)/22:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 5 5=25*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)/44:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 5 6=25*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(4*(J:ℚ)^2 + 52*(J:ℚ) + 417)/6864:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 5 7=175*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(4*(J:ℚ)^2 + 52*(J:ℚ) + 261)/13728:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 5 8=7*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(16*(J:ℚ)^4 + 416*(J:ℚ)^3 + 9160*(J:ℚ)^2 + 83928*(J:ℚ) + 308205)/329472:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq0,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq1,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq2,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq3,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq4,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq5,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq6,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq7,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq8]
  simp only [numerator,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c0,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c1,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c2,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c3,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c4,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c5,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c6,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c7,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c8]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+1) (2*u-2*1) (5-1) 5=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+5) 8:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 1 5 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X5
