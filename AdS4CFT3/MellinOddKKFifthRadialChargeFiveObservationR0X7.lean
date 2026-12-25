import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveCoeffBankR0
/-!
# Actual original regular observation at p=5, d=5, r=0, x=7

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X7
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-7168/261831813360975)*J^20 + (-14336/10473272534439)*J^19 + (-2557184/157099088016585)*J^18 + (3954944/12084545232045)*J^17 + (8488973696/785495440082925)*J^16 + (13161419264/157099088016585)*J^15 + (-20145637792/31419817603317)*J^14 + (-194983095328/12084545232045)*J^13 + (-76442876321924/785495440082925)*J^12 + (4890448325000/31419817603317)*J^11 + (788165423249687/157099088016585)*J^10 + (3729893051385277/157099088016585)*J^9 + (8397012609757576/785495440082925)*J^8 + (-41967465253739942/157099088016585)*J^7 + (-4449315943360799/5818484741355)*J^6 + (811820676425857/3491090844813)*J^5 + (33333221992336826/9697474568925)*J^4 + (488675962671092/215499434865)*J^3 + (-158743609251416/43099886973)*J^2 + (-126788272800/100465937)*J^1

theorem form_exact (J:ℕ):form (9/2) J 0 7=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 7 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 7 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 7 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 7 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 7 4=105*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 7 5=525*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)/22:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 7 6=175*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(4*(J:ℚ)^2 + 76*(J:ℚ) + 609)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 7 7=1225*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(4*(J:ℚ)^2 + 76*(J:ℚ) + 453)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 7 8=49*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(16*(J:ℚ)^4 + 608*(J:ℚ)^3 + 13768*(J:ℚ)^2 + 151848*(J:ℚ) + 654957)/54912:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 7 9=147*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(16*(J:ℚ)^4 + 608*(J:ℚ)^3 + 10568*(J:ℚ)^2 + 91048*(J:ℚ) + 317517)/36608:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 7 10=7*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(64*(J:ℚ)^6 + 3648*(J:ℚ)^5 + 146992*(J:ℚ)^4 + 3390816*(J:ℚ)^3 + 44471452*(J:ℚ)^2 + 312150468*(J:ℚ) + 919631349)/2489344:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq0,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq1,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq2,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq3,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq4,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq5,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq6,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq7,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq8,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq9,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq10]
  simp only [numerator,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c0,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c1,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c2,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c3,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c4,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c5,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c6,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c7,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c8,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c9,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c10]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((9/2:ℚ)+0) (2*u-2*0) (5-0) 7=
      numerator (2*u:ℕ)/poch (2*(9/2+(2*u:ℕ)-5)+7) 10:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(9/2:ℚ)) u 0 7 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X7
