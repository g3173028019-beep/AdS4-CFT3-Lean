import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveCoeffBankR0
/-!
# Actual original regular observation at p=5, d=5, r=0, x=3

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X3
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-7168/261831813360975)*J^20 + (-14336/17455454224065)*J^19 + (1792/1848224564901)*J^18 + (38225152/157099088016585)*J^17 + (112278656/71408676371175)*J^16 + (-24328192/1098595021095)*J^15 + (-35414120224/157099088016585)*J^14 + (132149139808/157099088016585)*J^13 + (127308838076/9697474568925)*J^12 + (-1906448671624/157099088016585)*J^11 + (-5717377892947/14281735274235)*J^10 + (-4496727813907/157099088016585)*J^9 + (492838114486396/71408676371175)*J^8 + (318655457484602/157099088016585)*J^7 + (-10642769759259589/157099088016585)*J^6 + (-332301363161201/52366362672195)*J^5 + (30781223607846614/87277271120325)*J^4 + (-653170393914724/5818484741355)*J^3 + (-96315647282456/129299660919)*J^2 + (744538575200/1306057181)*J^1

theorem form_exact (J:ℕ):form (9/2) J 0 3=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 3 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 3 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 3 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 3 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 3 4=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 3 5=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 3 6=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 3 7=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 3 8=7*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)/54912:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 3 9=21*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)/36608:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 0 3 10=7*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(4*(J:ℚ)^2 + 60*(J:ℚ) + 761)/2489344:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq0,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq1,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq2,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq3,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq4,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq5,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq6,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq7,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq8,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq9,MellinOddKKFifthRadialChargeFiveCoeffBankR0.eq10]
  simp only [numerator,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c0,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c1,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c2,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c3,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c4,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c5,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c6,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c7,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c8,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c9,MellinOddKKFifthRadialChargeFiveCoeffBankR0.c10]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((9/2:ℚ)+0) (2*u-2*0) (5-0) 3=
      numerator (2*u:ℕ)/poch (2*(9/2+(2*u:ℕ)-5)+3) 10:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(9/2:ℚ)) u 0 3 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR0X3
