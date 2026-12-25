import AdS4CFT3.MellinOddKKGroupedMarkedSupport
import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR1
/-!
# Actual original regular observation at p=3, d=6, r=1, x=9

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X9
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-7168/261831813360975)*J^20 + (-28672/52366362672195)*J^19 + (55552/4028181744015)*J^18 + (1808128/4028181744015)*J^17 + (292460672/261831813360975)*J^16 + (-82380032/952115684949)*J^15 + (-5050659488/4760578424745)*J^14 + (2889705056/17455454224065)*J^13 + (24356647110292/261831813360975)*J^12 + (37172535364832/52366362672195)*J^11 + (27998994082073/52366362672195)*J^10 + (-86185370325481/4028181744015)*J^9 + (-1261182317436664/9697474568925)*J^8 + (-11942865812158946/52366362672195)*J^7 + (12344042565711143/17455454224065)*J^6 + (142237699243451/34428903795)*J^5 + (60032578472312866/9697474568925)*J^4 + (-2953552803202484/646498304595)*J^3 + (-1101484570742584/43099886973)*J^2 + (-409404729212640/14366628991)*J^1 + (-971086233600/100465937)*J^0

theorem form_exact (J:ℕ):form (7/2) J 1 9=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 9 0=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 9 0 (by decide)
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 9 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 9 2=10080*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 9 3=15120*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21):=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 9 4=1260*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(4*(J:ℚ)^2 + 68*(J:ℚ) + 429)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 9 5=3150*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(4*(J:ℚ)^2 + 68*(J:ℚ) + 341)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 9 6=315*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(16*(J:ℚ)^4 + 544*(J:ℚ)^3 + 10280*(J:ℚ)^2 + 96152*(J:ℚ) + 348645)/572:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 9 7=2205*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(16*(J:ℚ)^4 + 544*(J:ℚ)^3 + 8200*(J:ℚ)^2 + 60792*(J:ℚ) + 180477)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 9 8=7*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(64*(J:ℚ)^6 + 3264*(J:ℚ)^5 + 112240*(J:ℚ)^4 + 2244000*(J:ℚ)^3 + 25492156*(J:ℚ)^2 + 154544076*(J:ℚ) + 390506985)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 9 9=63*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(64*(J:ℚ)^6 + 3264*(J:ℚ)^5 + 85360*(J:ℚ)^4 + 1330080*(J:ℚ)^3 + 12415036*(J:ℚ)^2 + 64294476*(J:ℚ) + 142492185)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 9 10=7*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 21)*(256*(J:ℚ)^8 + 17408*(J:ℚ)^7 + 931072*(J:ℚ)^6 + 29876480*(J:ℚ)^5 + 598565344*(J:ℚ)^4 + 7656972992*(J:ℚ)^3 + 61086586128*(J:ℚ)^2 + 277893814320*(J:ℚ) + 551701089225)/2489344:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq8,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq9,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq10]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c8,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c9,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c10]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+1) (2*u-2*1) (6-1) 9=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+9) 10:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 1 9 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X9
