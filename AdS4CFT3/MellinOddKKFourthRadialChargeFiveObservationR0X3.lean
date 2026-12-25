import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveCoeffBankR0
import AdS4CFT3.MellinOddKKFourthRadialAngularForm
/-!
# Exact original depth-4, charge-5 observation r=0, x=3

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR0X3
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((1792/479643053175)*J^16 + (57344/479643053175)*J^15 + (24832/36895619475)*J^14 + (-7396096/479643053175)*J^13 + (-19016032/95928610635)*J^12 + (1312832/479643053175)*J^11 + (4565856368/479643053175)*J^10 + (12254670832/479643053175)*J^9 + (-86626452721/479643053175)*J^8 + (-315964429556/479643053175)*J^7 + (6786774806/3963992175)*J^6 + (2905337871664/479643053175)*J^5 + (-1613260686787/159881017725)*J^4 + (-192562220876/10658734515)*J^3 + (122268662684/3552911505)*J^2 + (-94902416/7177599)*J^1)/(1)

theorem form_exact (J:ℕ):form (9/2) J 0 3=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fourth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 3 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 3 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 3 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 3 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 3 4=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 3 5=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 3 6=5*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 3 7=35*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 3 8=7*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(4*(J:ℚ)^2 + 60*(J:ℚ) + 605)/329472:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq0,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq1,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq2,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq3,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq4,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq5,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq6,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq7,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq8]
  simp only [numerator,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c0,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c1,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c2,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c3,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c4,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c5,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c6,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c7,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c8]
  ring

theorem actual (u:ℕ) (H:4≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((9/2:ℚ)+0) (2*u-2*0) (4-0) 3=
      numerator (2*u:ℕ)/poch (2*(9/2+(2*u:ℕ)-4)+3) 8:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(9/2:ℚ)) u 0 3 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR0X3
