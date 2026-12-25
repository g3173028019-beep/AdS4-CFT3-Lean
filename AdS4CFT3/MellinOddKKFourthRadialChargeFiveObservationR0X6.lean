import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFourthRadialChargeFiveCoeffBankR0
import AdS4CFT3.MellinOddKKFourthRadialAngularForm
/-!
# Exact original depth-4, charge-5 observation r=0, x=6

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR0X6
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((1792/479643053175)*J^16 + (7168/43603913925)*J^15 + (190208/95928610635)*J^14 + (-146944/8720782785)*J^13 + (-308591456/479643053175)*J^12 + (-2578100224/479643053175)*J^11 + (466226512/95928610635)*J^10 + (35785712288/95928610635)*J^9 + (1161824577911/479643053175)*J^8 + (1803017401804/479643053175)*J^7 + (-2421927676178/95928610635)*J^6 + (-12550312334224/95928610635)*J^5 + (-9799944203833/53293672575)*J^4 + (5223290731508/53293672575)*J^3 + (1068220434604/3552911505)*J^2 + (-36031984/552123)*J^1)/(1)

theorem form_exact (J:ℕ):form (9/2) J 0 6=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fourth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 6 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 6 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 6 2=20*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 23):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 6 3=30*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 23):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 6 4=15*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 23)*(4*(J:ℚ)^2 + 72*(J:ℚ) + 363)/22:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 6 5=25*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 23)*(12*(J:ℚ)^2 + 216*(J:ℚ) + 1001)/44:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 6 6=25*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 23)*(16*(J:ℚ)^4 + 576*(J:ℚ)^3 + 9752*(J:ℚ)^2 + 82224*(J:ℚ) + 265881)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 6 7=35*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 23)*(80*(J:ℚ)^4 + 2880*(J:ℚ)^3 + 42520*(J:ℚ)^2 + 298800*(J:ℚ) + 818037)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (9/2) J 4 0 6 8=7*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 23)*(64*(J:ℚ)^6 + 3456*(J:ℚ)^5 + 108304*(J:ℚ)^4 + 2032704*(J:ℚ)^3 + 21895660*(J:ℚ)^2 + 125290008*(J:ℚ) + 294638355)/329472:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq0,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq1,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq2,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq3,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq4,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq5,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq6,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq7,MellinOddKKFourthRadialChargeFiveCoeffBankR0.eq8]
  simp only [numerator,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c0,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c1,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c2,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c3,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c4,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c5,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c6,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c7,MellinOddKKFourthRadialChargeFiveCoeffBankR0.c8]
  ring

theorem actual (u:ℕ) (H:4≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((9/2:ℚ)+0) (2*u-2*0) (4-0) 6=
      numerator (2*u:ℕ)/poch (2*(9/2+(2*u:ℕ)-4)+6) 8:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(9/2:ℚ)) u 0 6 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeFiveObservationR0X6
