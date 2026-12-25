import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveCoeffBankR2
/-!
# Actual original regular observation at p=5, d=5, r=2, x=5

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR2X5
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-64/2428618725)*J^12 + (-128/809539575)*J^11 + (4304/485723745)*J^10 + (61712/809539575)*J^9 + (-561668/809539575)*J^8 + (-167744/20757425)*J^7 + (10546087/2428618725)*J^6 + (186452213/809539575)*J^5 + (1039326383/2428618725)*J^4 + (-1388306741/809539575)*J^3 + (-1578710258/269846525)*J^2 + (-173855976/53969305)*J^1 + (29804544/10793861)*J^0

theorem form_exact (J:ℕ):form (9/2) J 2 5=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 2 5 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 2 5 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 2 5 2=30*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 21)/13:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 2 5 3=45*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 21)/13:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 2 5 4=(2*(J:ℚ) + 9)*(2*(J:ℚ) + 21)*(4*(J:ℚ)^2 + 60*(J:ℚ) + 401)/52:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 2 5 5=5*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 21)*(4*(J:ℚ)^2 + 60*(J:ℚ) + 281)/104:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 2 5 6=(2*(J:ℚ) + 9)*(2*(J:ℚ) + 21)*(16*(J:ℚ)^4 + 480*(J:ℚ)^3 + 9640*(J:ℚ)^2 + 90600*(J:ℚ) + 315109)/14144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq0,MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq1,MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq2,MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq3,MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq4,MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq5,MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq6]
  simp only [numerator,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c0,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c1,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c2,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c3,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c4,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c5,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c6]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((9/2:ℚ)+2) (2*u-2*2) (5-2) 5=
      numerator (2*u:ℕ)/poch (2*(9/2+(2*u:ℕ)-5)+5) 6:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(9/2:ℚ)) u 2 5 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR2X5
