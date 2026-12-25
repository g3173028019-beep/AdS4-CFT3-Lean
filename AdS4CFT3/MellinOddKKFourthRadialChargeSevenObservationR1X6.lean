import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenCoeffBankR1
/-!
# Actual original regular observation at p=7, d=4, r=1, x=6

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR1X6
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-64/2428618725)*J^12 + (-704/809539575)*J^11 + (-7184/2428618725)*J^10 + (56048/269846525)*J^9 + (464156/161907915)*J^8 + (972964/269846525)*J^7 + (-17566499/97144749)*J^6 + (-1114873009/809539575)*J^5 + (-5300262391/2428618725)*J^4 + (4303115919/269846525)*J^3 + (22300231966/269846525)*J^2 + (7537834104/53969305)*J^1 + (59609088/830297)*J^0

theorem form_exact (J:ℕ):form (11/2) J 1 6=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fourth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 6 0=720:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 6 1=360:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 6 2=90*(4*(J:ℚ)^2 + 80*(J:ℚ) + 403)/13:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 6 3=45*(12*(J:ℚ)^2 + 240*(J:ℚ) + 1157)/13:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 6 4=3*(16*(J:ℚ)^4 + 640*(J:ℚ)^3 + 11000*(J:ℚ)^2 + 92000*(J:ℚ) + 292929)/104:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 6 5=15*(16*(J:ℚ)^4 + 640*(J:ℚ)^3 + 10040*(J:ℚ)^2 + 72800*(J:ℚ) + 201201)/208:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 6 6=(64*(J:ℚ)^6 + 3840*(J:ℚ)^5 + 121360*(J:ℚ)^4 + 2294400*(J:ℚ)^3 + 25115116*(J:ℚ)^2 + 145822320*(J:ℚ) + 345016035)/14144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq0,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq1,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq2,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq3,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq4,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq5,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq6]
  simp only [numerator,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c0,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c1,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c2,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c3,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c4,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c5,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c6]
  ring

theorem actual (u:ℕ) (H:4≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((11/2:ℚ)+1) (2*u-2*1) (4-1) 6=
      numerator (2*u:ℕ)/poch (2*(11/2+(2*u:ℕ)-4)+6) 6:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(11/2:ℚ)) u 1 6 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR1X6
