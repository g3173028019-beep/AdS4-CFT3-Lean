import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveCoeffBankR2
/-!
# Actual original regular observation at p=5, d=5, r=2, x=0

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR2X0
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFifthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-64/2428618725)*J^12 + (64/269846525)*J^11 + (14896/2428618725)*J^10 + (-54448/809539575)*J^9 + (-307604/809539575)*J^8 + (1676332/269846525)*J^7 + (-8336327/2428618725)*J^6 + (-50762783/269846525)*J^5 + (1619230781/2428618725)*J^4 + (55513537/809539575)*J^3 + (-591900266/269846525)*J^2 + (-1479576/269846525)*J^1 + (1608768/3174665)*J^0

theorem form_exact (J:ℕ):form (9/2) J 2 0=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fifth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 2 0 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 2 0 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 2 0 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 2 0 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 2 0 4=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 2 0 5=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (9/2) J 5 2 0 6=(2*(J:ℚ) - 1)*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)/14144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq0,MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq1,MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq2,MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq3,MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq4,MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq5,MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq6]
  simp only [numerator,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c0,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c1,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c2,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c3,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c4,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c5,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c6]
  ring

theorem actual (u:ℕ) (H:5≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((9/2:ℚ)+2) (2*u-2*2) (5-2) 0=
      numerator (2*u:ℕ)/poch (2*(9/2+(2*u:ℕ)-5)+0) 6:=by
  have E:=MellinOddKKFifthRadialAngularForm.observation (by norm_num:0<(9/2:ℚ)) u 2 0 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR2X0
