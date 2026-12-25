import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveCoeffBankR1
import AdS4CFT3.MellinOddKKFourthRadialAngularForm
/-!
# Exact original depth-4, charge-5 observation r=1, x=4

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR1X4
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-64/657946575)*J^12 + (-128/73105175)*J^11 + (6928/657946575)*J^10 + (77648/219315525)*J^9 + (235996/219315525)*J^8 + (-1051344/73105175)*J^7 + (-52589561/657946575)*J^6 + (8556843/73105175)*J^5 + (70395451/59813325)*J^4 + (-3283109/219315525)*J^3 + (-453672788/73105175)*J^2 + (-69048084/73105175)*J^1 + (157151232/14621035)*J^0)/(1)

theorem form_exact (J:ℕ):form (9/2) J 1 4=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fourth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 4 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 4 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 4 2=6*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 21)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 4 3=9*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 21)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 4 4=9*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 21)*(4*(J:ℚ)^2 + 60*(J:ℚ) + 265)/572:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 4 5=15*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 21)*(12*(J:ℚ)^2 + 180*(J:ℚ) + 691)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 4 6=(2*(J:ℚ) + 9)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 21)*(4*(J:ℚ)^2 + 60*(J:ℚ) + 785)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq0,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq1,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq2,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq3,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq4,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq5,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq6]
  simp only [numerator,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c0,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c1,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c2,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c3,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c4,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c5,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c6]
  ring

theorem actual (u:ℕ) (H:4≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((9/2:ℚ)+1) (2*u-2*1) (4-1) 4=
      numerator (2*u:ℕ)/poch (2*(9/2+(2*u:ℕ)-4)+4) 6:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(9/2:ℚ)) u 1 4 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR1X4
