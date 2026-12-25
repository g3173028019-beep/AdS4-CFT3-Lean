import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeThreeCoeffBankR1
import AdS4CFT3.MellinOddKKFifthRadialAngularForm
/-!
# Exact original depth-5, charge-3 observation r=1, x=7

The genuine finite marked shell and beta moments determine this
polynomial at every regular spin. Its exact inverse denominator
is retained before radial normalization. No finite-spin fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X7
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=((1792/479643053175)*J^16 + (28672/479643053175)*J^15 + (-525056/479643053175)*J^14 + (-13427456/479643053175)*J^13 + (-31331552/479643053175)*J^12 + (1319015488/479643053175)*J^11 + (12200890352/479643053175)*J^10 + (6128322032/479643053175)*J^9 + (-432928002577/479643053175)*J^8 + (-13553541988/2838124575)*J^7 + (-1907290208866/479643053175)*J^6 + (19590899080424/479643053175)*J^5 + (176210863549/1321330725)*J^4 + (3155843036668/53293672575)*J^3 + (-139854243172/394767945)*J^2 + (-140136595312/236860767)*J^1 + (-610140160/2392533)*J^0)/(1)

theorem form_exact (J:ℕ):form (7/2) J 1 7=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 7 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 7 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 7 2=140*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 7 3=210*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 7 4=35*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(4*(J:ℚ)^2 + 60*(J:ℚ) + 365)/22:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 7 5=175*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(4*(J:ℚ)^2 + 60*(J:ℚ) + 277)/44:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 7 6=35*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(16*(J:ℚ)^4 + 480*(J:ℚ)^3 + 8744*(J:ℚ)^2 + 77160*(J:ℚ) + 262245)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 7 7=245*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(16*(J:ℚ)^4 + 480*(J:ℚ)^3 + 6664*(J:ℚ)^2 + 45960*(J:ℚ) + 127357)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 5 1 7 8=7*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(64*(J:ℚ)^6 + 2880*(J:ℚ)^5 + 96880*(J:ℚ)^4 + 1826400*(J:ℚ)^3 + 19401916*(J:ℚ)^2 + 109858740*(J:ℚ) + 259320105)/329472:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero]
    <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq0,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq1,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq2,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq3,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq4,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq5,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq6,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq7,MellinOddKKFifthRadialChargeThreeCoeffBankR1.eq8]
  simp only [numerator,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c0,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c1,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c2,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c3,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c4,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c5,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c6,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c7,MellinOddKKFifthRadialChargeThreeCoeffBankR1.c8]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+1) (2*u-2*1) (5-1) 7=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-5)+7) 8:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 1 7 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeThreeObservationR1X7
