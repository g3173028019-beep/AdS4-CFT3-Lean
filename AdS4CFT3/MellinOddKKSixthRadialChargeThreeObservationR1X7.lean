import AdS4CFT3.MellinOddKKGroupedMarkedSupport
import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR1
/-!
# Actual original regular observation at p=3, d=6, r=1, x=7

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X7
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-7168/261831813360975)*J^20 + (-14336/52366362672195)*J^19 + (12544/840102074955)*J^18 + (35608832/157099088016585)*J^17 + (-1408475264/785495440082925)*J^16 + (-7707524608/157099088016585)*J^15 + (-16175873056/157099088016585)*J^14 + (48684348832/14281735274235)*J^13 + (5853467442452/261831813360975)*J^12 + (-1733881503256/31419817603317)*J^11 + (-141549131721977/157099088016585)*J^10 + (-39269940037027/31419817603317)*J^9 + (10556860047650546/785495440082925)*J^8 + (6965214332112106/157099088016585)*J^7 + (-2057555873259005/31419817603317)*J^6 + (-280223257143893/646498304595)*J^5 + (-776318243285452/6713636240025)*J^4 + (1911672082799444/1163696948271)*J^3 + (190115178551872/129299660919)*J^2 + (-274642948758080/129299660919)*J^1 + (-3160526028800/1306057181)*J^0

theorem form_exact (J:ℕ):form (7/2) J 1 7=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 7 0=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 7 0 (by decide)
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 7 1=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 7 1 (by decide)
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 7 2=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 7 2 (by decide)
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 7 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 7 4=105*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 7 5=525*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)/22:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 7 6=175*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(4*(J:ℚ)^2 + 60*(J:ℚ) + 473)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 7 7=1225*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(4*(J:ℚ)^2 + 60*(J:ℚ) + 317)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 7 8=49*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(16*(J:ℚ)^4 + 480*(J:ℚ)^3 + 10504*(J:ℚ)^2 + 103560*(J:ℚ) + 401725)/54912:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 7 9=147*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(16*(J:ℚ)^4 + 480*(J:ℚ)^3 + 7304*(J:ℚ)^2 + 55560*(J:ℚ) + 173085)/36608:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 7 10=7*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(64*(J:ℚ)^6 + 2880*(J:ℚ)^5 + 114352*(J:ℚ)^4 + 2350560*(J:ℚ)^3 + 27377884*(J:ℚ)^2 + 170530260*(J:ℚ) + 448328925)/2489344:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq8,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq9,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq10]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c8,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c9,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c10]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+1) (2*u-2*1) (6-1) 7=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+7) 10:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 1 7 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X7
