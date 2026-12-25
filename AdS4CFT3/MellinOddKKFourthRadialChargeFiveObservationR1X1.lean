import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveCoeffBankR1
import AdS4CFT3.MellinOddKKFourthRadialAngularForm
/-!
# Exact original depth-4, charge-5 observation r=1, x=1

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR1X1
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-64/657946575)*J^12 + (-64/73105175)*J^11 + (11248/657946575)*J^10 + (5072/43863105)*J^9 + (-277844/219315525)*J^8 + (-346332/73105175)*J^7 + (29567749/657946575)*J^6 + (766797/14621035)*J^5 + (-412519729/657946575)*J^4 + (-20254387/219315525)*J^3 + (244455792/73105175)*J^2 + (-6195756/14621035)*J^1 + (-15953616/2924207)*J^0)/(1)

theorem form_exact (J:ℕ):form (9/2) J 1 1=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fourth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 1 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 1 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 1 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 1 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 1 4=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 1 5=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 1 6=(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq0,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq1,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq2,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq3,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq4,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq5,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq6]
  simp only [numerator,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c0,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c1,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c2,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c3,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c4,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c5,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c6]
  ring

theorem actual (u:ℕ) (H:4≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((9/2:ℚ)+1) (2*u-2*1) (4-1) 1=
      numerator (2*u:ℕ)/poch (2*(9/2+(2*u:ℕ)-4)+1) 6:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(9/2:ℚ)) u 1 1 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR1X1
