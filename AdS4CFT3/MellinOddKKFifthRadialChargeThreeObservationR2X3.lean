import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR2
import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=2, x=3

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR2X3
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-64/657946575)*J^12 + (64/73105175)*J^11 + (12784/657946575)*J^10 + (-32432/219315525)*J^9 + (-288212/219315525)*J^8 + (657196/73105175)*J^7 + (23745541/657946575)*J^6 + (-16578031/73105175)*J^5 + (-10300441/26317863)*J^4 + (8081219/3987555)*J^3 + (7413808/2924207)*J^2 + (-16835100/2924207)*J^1 + (-21848400/2924207)*J^0)/(1)

theorem form_exact (J:ℕ):form (7/2) J 2 3=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 3 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 3 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 3 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 3 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 3 4=9*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 3 5=45*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 3 6=(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(4*(J:ℚ)^2 + 40*(J:ℚ) + 379)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq0,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq1,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq2,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq3,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq4,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq5,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq6]
  simp only [numerator,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c0,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c1,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c2,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c3,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c4,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c5,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c6]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+2) (2*u-2*2) (5-2) 3=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+3) 6:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 2 3 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR2X3
