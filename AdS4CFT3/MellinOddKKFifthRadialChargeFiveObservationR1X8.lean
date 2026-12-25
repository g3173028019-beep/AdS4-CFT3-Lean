import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveCoeffBankR1
/-!
# Actual original regular observation at p=5, d=5, r=1, x=8

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X8
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(1792/3232491522975)*J^16 + (57344/3232491522975)*J^15 + (-12544/293862865725)*J^14 + (-5291776/646498304595)*J^13 + (-322553056/3232491522975)*J^12 + (366892736/1077497174325)*J^11 + (53761545712/3232491522975)*J^10 + (79665536048/646498304595)*J^9 + (-17371484417/190146560175)*J^8 + (-21160453005748/3232491522975)*J^7 + (-126012909018122/3232491522975)*J^6 + (-13927609726016/215499434865)*J^5 + (981376560766903/3232491522975)*J^4 + (666485536044244/359165724775)*J^3 + (1475232909134516/359165724775)*J^2 + (293743754555664/71833144955)*J^1 + (135952072704/100465937)*J^0

theorem form_exact (J:ℕ):form (9/2) J 1 8=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 8 0=40320:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 8 1=20160:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 8 2=5040*(4*(J:ℚ)^2 + 76*(J:ℚ) + 369)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 8 3=2520*(12*(J:ℚ)^2 + 228*(J:ℚ) + 1063)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 8 4=315*(16*(J:ℚ)^4 + 608*(J:ℚ)^3 + 9928*(J:ℚ)^2 + 78888*(J:ℚ) + 240877)/143:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 8 5=315*(80*(J:ℚ)^4 + 3040*(J:ℚ)^3 + 45480*(J:ℚ)^2 + 315400*(J:ℚ) + 838929)/286:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 8 6=7*(64*(J:ℚ)^6 + 3648*(J:ℚ)^5 + 109360*(J:ℚ)^4 + 1960800*(J:ℚ)^3 + 20421916*(J:ℚ)^2 + 113327172*(J:ℚ) + 257866245)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 8 7=7*(448*(J:ℚ)^6 + 25536*(J:ℚ)^5 + 664720*(J:ℚ)^4 + 9895200*(J:ℚ)^3 + 86696932*(J:ℚ)^2 + 415804284*(J:ℚ) + 839778615)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 1 8 8=7*(256*(J:ℚ)^8 + 19456*(J:ℚ)^7 + 903424*(J:ℚ)^6 + 26912512*(J:ℚ)^5 + 511278304*(J:ℚ)^4 + 6194327104*(J:ℚ)^3 + 46465864656*(J:ℚ)^2 + 196765522128*(J:ℚ) + 358888954905)/622336:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq0,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq1,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq2,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq3,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq4,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq5,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq6,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq7,MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq8]
  simp only [numerator,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c0,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c1,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c2,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c3,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c4,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c5,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c6,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c7,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c8]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((9/2:ℚ)+1) (2*u-2*1) (5-1) 8=
      numerator (2*u:ℕ)/poch (2*(9/2+(2*u:ℕ)-5)+8) 8:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(9/2:ℚ)) u 1 8 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X8
