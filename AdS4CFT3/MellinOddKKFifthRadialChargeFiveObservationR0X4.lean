import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveCoeffBankR0
/-!
# Actual original regular observation at p=5, d=5, r=0, x=4

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X4
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-7168/261831813360975)*J^20 + (-50176/52366362672195)*J^19 + (-410368/157099088016585)*J^18 + (8610560/31419817603317)*J^17 + (2532493696/785495440082925)*J^16 + (-184402048/14281735274235)*J^15 + (-4596251872/12084545232045)*J^14 + (-1501932704/1848224564901)*J^13 + (1176799403476/71408676371175)*J^12 + (11591628597572/157099088016585)*J^11 + (-4779915408949/14281735274235)*J^10 + (-66559729300409/31419817603317)*J^9 + (2749768743567206/785495440082925)*J^8 + (4602317444074202/157099088016585)*J^7 + (-30107586962051/1342727248005)*J^6 + (-701748074411737/3491090844813)*J^5 + (3921226204666708/29092423706775)*J^4 + (1069988589192772/1939494913785)*J^3 + (-24565073415232/43099886973)*J^2 + (99899083200/1306057181)*J^1

theorem form_exact (J:ℕ):form (9/2) J 0 4=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 4 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 4 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 4 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 4 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 4 4=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 4 5=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 4 6=5*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 4 7=35*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 4 8=7*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(4*(J:ℚ)^2 + 64*(J:ℚ) + 375)/27456:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 4 9=21*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(4*(J:ℚ)^2 + 64*(J:ℚ) + 295)/18304:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 4 10=7*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(16*(J:ℚ)^4 + 512*(J:ℚ)^3 + 10424*(J:ℚ)^2 + 101248*(J:ℚ) + 358545)/2489344:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq0,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq1,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq2,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq3,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq4,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq5,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq6,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq7,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq8,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq9,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq10]
  simp only [numerator,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c0,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c1,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c2,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c3,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c4,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c5,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c6,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c7,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c8,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c9,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c10]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((9/2:ℚ)+0) (2*u-2*0) (5-0) 4=
      numerator (2*u:ℕ)/poch (2*(9/2+(2*u:ℕ)-5)+4) 10:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(9/2:ℚ)) u 0 4 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X4
