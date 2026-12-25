import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenCoeffBankR0
/-!
# Actual original regular observation at p=7, d=4, r=0, x=1

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X1
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(1792/3232491522975)*J^16 + (7168/359165724775)*J^15 + (41216/293862865725)*J^14 + (-2530304/1077497174325)*J^13 + (-8445472/293862865725)*J^12 + (101800832/1077497174325)*J^11 + (5922658448/3232491522975)*J^10 + (-34240192/21127395575)*J^9 + (-112244629/2054985075)*J^8 + (17635600724/1077497174325)*J^7 + (202081629302/248653194075)*J^6 + (-270007615304/1077497174325)*J^5 + (-156963496949/27628132675)*J^4 + (13099735068/4225479115)*J^3 + (206685108756/14366628991)*J^2 + (-16103026800/1306057181)*J^1

theorem form_exact (J:ℕ):form (11/2) J 0 1=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fourth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 1 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 1 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 1 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 1 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 1 4=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 1 5=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 1 6=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 1 7=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 1 8=7*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(2*(J:ℚ) + 27)/622336:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq0,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq1,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq2,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq3,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq4,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq5,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq6,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq7,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq8]
  simp only [numerator,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c0,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c1,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c2,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c3,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c4,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c5,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c6,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c7,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c8]
  ring

theorem actual (u:ℕ) (H:4≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((11/2:ℚ)+0) (2*u-2*0) (4-0) 1=
      numerator (2*u:ℕ)/poch (2*(11/2+(2*u:ℕ)-4)+1) 8:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(11/2:ℚ)) u 0 1 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X1
