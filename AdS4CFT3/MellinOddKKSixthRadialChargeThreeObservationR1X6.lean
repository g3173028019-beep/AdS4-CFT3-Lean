import AdS4CFT3.MellinOddKKGroupedMarkedSupport
import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR1
/-!
# Actual original regular observation at p=3, d=6, r=1, x=6

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X6
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-7168/261831813360975)*J^20 + (-7168/52366362672195)*J^19 + (464128/31419817603317)*J^18 + (20179712/157099088016585)*J^17 + (-1902813824/785495440082925)*J^16 + (-4632765568/157099088016585)*J^15 + (3886984864/31419817603317)*J^14 + (402759675104/157099088016585)*J^13 + (609471746396/785495440082925)*J^12 + (-1453817271052/14281735274235)*J^11 + (-7207641405919/31419817603317)*J^10 + (318137475990391/157099088016585)*J^9 + (5531021889842246/785495440082925)*J^8 + (-3139350079709126/157099088016585)*J^7 + (-988340395516333/10473272534439)*J^6 + (1433718589873127/17455454224065)*J^5 + (5822509065615956/9697474568925)*J^4 + (-10982951461436/387898982757)*J^3 + (-19344267016928/11754514629)*J^2 + (-14481582100160/43099886973)*J^1 + (1857876787200/1306057181)*J^0

theorem form_exact (J:ℕ):form (7/2) J 1 6=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 6 0=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 6 0 (by decide)
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 6 1=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 6 1 (by decide)
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 6 2=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 6 2 (by decide)
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 6 3=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 6 3 (by decide)
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 6 4=15*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)/11:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 6 5=75*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)/22:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 6 6=75*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(4*(J:ℚ)^2 + 56*(J:ℚ) + 271)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 6 7=525*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(4*(J:ℚ)^2 + 56*(J:ℚ) + 219)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 6 8=35*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(16*(J:ℚ)^4 + 448*(J:ℚ)^3 + 7736*(J:ℚ)^2 + 64400*(J:ℚ) + 193905)/54912:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 6 9=105*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(16*(J:ℚ)^4 + 448*(J:ℚ)^3 + 5816*(J:ℚ)^2 + 37520*(J:ℚ) + 93777)/36608:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 6 10=7*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(64*(J:ℚ)^6 + 2688*(J:ℚ)^5 + 90064*(J:ℚ)^4 + 1643712*(J:ℚ)^3 + 16574092*(J:ℚ)^2 + 88163880*(J:ℚ) + 190151775)/2489344:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq8,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq9,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq10]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c8,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c9,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c10]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+1) (2*u-2*1) (6-1) 6=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+6) 10:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 1 6 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X6
