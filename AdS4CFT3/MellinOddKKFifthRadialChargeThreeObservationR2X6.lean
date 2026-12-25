import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR2
import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=2, x=6

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR2X6
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-64/657946575)*J^12 + (19984/657946575)*J^10 + (6352/43863105)*J^9 + (-518564/219315525)*J^8 + (-299752/14621035)*J^7 + (348727/657946575)*J^6 + (7479799/14621035)*J^5 + (1299458681/657946575)*J^4 + (105058991/43863105)*J^3 + (-92189204/73105175)*J^2 + (-418212/86515)*J^1 + (-7999488/2924207)*J^0)/(1)

theorem form_exact (J:ℕ):form (7/2) J 2 6=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 6 0=720:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 6 1=360:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 6 2=90*(4*(J:ℚ)^2 + 52*(J:ℚ) + 177)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 6 3=45*(12*(J:ℚ)^2 + 156*(J:ℚ) + 487)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 6 4=45*(16*(J:ℚ)^4 + 416*(J:ℚ)^3 + 5320*(J:ℚ)^2 + 34008*(J:ℚ) + 78445)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 6 5=45*(80*(J:ℚ)^4 + 2080*(J:ℚ)^3 + 22440*(J:ℚ)^2 + 115960*(J:ℚ) + 226449)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 2 6 6=(64*(J:ℚ)^6 + 2496*(J:ℚ)^5 + 63280*(J:ℚ)^4 + 942240*(J:ℚ)^3 + 7772956*(J:ℚ)^2 + 33310524*(J:ℚ) + 56758725)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq0,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq1,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq2,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq3,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq4,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq5,MellinOddKKFifthRadialChargeThreeCoeffBankR2.eq6]
  simp only [numerator,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c0,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c1,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c2,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c3,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c4,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c5,MellinOddKKFifthRadialChargeThreeCoeffBankR2.c6]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+2) (2*u-2*2) (5-2) 6=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+6) 6:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 2 6 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR2X6
