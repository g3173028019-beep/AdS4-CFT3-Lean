import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveCoeffBankR1
import AdS4CFT3.MellinOddKKFourthRadialAngularForm
/-!
# Exact original depth-4, charge-5 observation r=1, x=6

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR1X6
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((-64/657946575)*J^12 + (-512/219315525)*J^11 + (3088/657946575)*J^10 + (8496/14621035)*J^9 + (1083196/219315525)*J^8 + (-788552/73105175)*J^7 + (-235342841/657946575)*J^6 + (-76165967/43863105)*J^5 + (-188314549/657946575)*J^4 + (1773489881/73105175)*J^3 + (6181802842/73105175)*J^2 + (1637165688/14621035)*J^1 + (12386304/265837)*J^0)/(1)

theorem form_exact (J:ℕ):form (9/2) J 1 6=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fourth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 6 0=720:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 6 1=360:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 6 2=90*(4*(J:ℚ)^2 + 68*(J:ℚ) + 297)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 6 3=45*(12*(J:ℚ)^2 + 204*(J:ℚ) + 847)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 6 4=45*(16*(J:ℚ)^4 + 544*(J:ℚ)^3 + 8200*(J:ℚ)^2 + 60792*(J:ℚ) + 171325)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 6 5=45*(80*(J:ℚ)^4 + 2720*(J:ℚ)^3 + 36840*(J:ℚ)^2 + 233240*(J:ℚ) + 566049)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 1 6 6=(64*(J:ℚ)^6 + 3264*(J:ℚ)^5 + 92080*(J:ℚ)^4 + 1558560*(J:ℚ)^3 + 15160156*(J:ℚ)^2 + 77946156*(J:ℚ) + 163105965)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq0,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq1,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq2,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq3,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq4,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq5,MellinOddKKFourthRadialChargeFiveCoeffBankR1.eq6]
  simp only [numerator,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c0,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c1,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c2,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c3,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c4,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c5,MellinOddKKFourthRadialChargeFiveCoeffBankR1.c6]
  ring

theorem actual (u:ℕ) (H:4≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((9/2:ℚ)+1) (2*u-2*1) (4-1) 6=
      numerator (2*u:ℕ)/poch (2*(9/2+(2*u:ℕ)-4)+6) 6:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(9/2:ℚ)) u 1 6 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR1X6
