import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveCoeffBankR0
/-!
# Actual original regular observation at p=5, d=5, r=0, x=6

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X6
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-7168/261831813360975)*J^20 + (-7168/5818484741355)*J^19 + (-353024/31419817603317)*J^18 + (9958144/31419817603317)*J^17 + (36262784/4647902012325)*J^16 + (1169757568/31419817603317)*J^15 + (-19498458208/31419817603317)*J^14 + (-275810693408/31419817603317)*J^13 + (-78222926348/3232491522975)*J^12 + (3587873349716/14281735274235)*J^11 + (62253638574217/31419817603317)*J^10 + (42813957781/23606174007)*J^9 + (-20979436726868144/785495440082925)*J^8 + (-12117957675016118/157099088016585)*J^7 + (3539191148362709/31419817603317)*J^6 + (229067421239383/387898982757)*J^5 + (-8785177487112226/87277271120325)*J^4 + (-9781896526544156/5818484741355)*J^3 + (88042987832/11754514629)*J^2 + (10695055200/9133267)*J^1

theorem form_exact (J:ℕ):form (9/2) J 0 6=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 6 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 6 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 6 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 6 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 6 4=15*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 6 5=75*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)/22:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 6 6=75*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(4*(J:ℚ)^2 + 72*(J:ℚ) + 399)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 6 7=525*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(4*(J:ℚ)^2 + 72*(J:ℚ) + 347)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 6 8=35*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(16*(J:ℚ)^4 + 576*(J:ℚ)^3 + 10808*(J:ℚ)^2 + 101232*(J:ℚ) + 357489)/54912:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 6 9=105*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(16*(J:ℚ)^4 + 576*(J:ℚ)^3 + 8888*(J:ℚ)^2 + 66672*(J:ℚ) + 195921)/36608:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 6 10=7*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(64*(J:ℚ)^6 + 3456*(J:ℚ)^5 + 120784*(J:ℚ)^4 + 2481984*(J:ℚ)^3 + 28828300*(J:ℚ)^2 + 177294168*(J:ℚ) + 447456735)/2489344:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq0,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq1,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq2,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq3,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq4,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq5,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq6,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq7,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq8,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq9,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq10]
  simp only [numerator,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c0,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c1,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c2,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c3,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c4,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c5,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c6,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c7,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c8,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c9,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c10]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((9/2:ℚ)+0) (2*u-2*0) (5-0) 6=
      numerator (2*u:ℕ)/poch (2*(9/2+(2*u:ℕ)-5)+6) 10:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(9/2:ℚ)) u 0 6 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X6
