import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR2
import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=2, x=5

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR2X5
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-64/657946575)*J^12 + (64/219315525)*J^11 + (1616/59813325)*J^10 + (1168/43863105)*J^9 + (-488564/219315525)*J^8 + (-525196/73105175)*J^7 + (35544973/657946575)*J^6 + (10927963/43863105)*J^5 + (-147831019/657946575)*J^4 + (-510789251/219315525)*J^3 + (-208602686/73105175)*J^2 + (9887688/14621035)*J^1 + (5620608/2924207)*J^0)/(1)

theorem form_exact (J:ℕ):form (7/2) J 2 5=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 5 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 5 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 5 2=30*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 17)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 5 3=45*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 17)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 5 4=15*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 17)*(4*(J:ℚ)^2 + 48*(J:ℚ) + 303)/572:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 5 5=75*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 17)*(4*(J:ℚ)^2 + 48*(J:ℚ) + 199)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 5 6=(2*(J:ℚ) + 7)*(2*(J:ℚ) + 17)*(16*(J:ℚ)^4 + 384*(J:ℚ)^3 + 7256*(J:ℚ)^2 + 59424*(J:ℚ) + 183465)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq0,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq1,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq2,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq3,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq4,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq5,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq6]
  simp only [numerator,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c0,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c1,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c2,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c3,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c4,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c5,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c6]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+2) (2*u-2*2) (5-2) 5=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+5) 6:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 2 5 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR2X5
