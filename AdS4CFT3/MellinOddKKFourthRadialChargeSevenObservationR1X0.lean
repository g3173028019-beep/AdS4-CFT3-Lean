import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenCoeffBankR1
/-!
# Actual original regular observation at p=7, d=4, r=1, x=0

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR1X0
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-64/2428618725)*J^12 + (-64/161907915)*J^11 + (10672/2428618725)*J^10 + (49552/809539575)*J^9 + (-309428/809539575)*J^8 + (-831124/269846525)*J^7 + (2620049/142859925)*J^6 + (32783063/809539575)*J^5 + (-700972717/2428618725)*J^4 + (-108402223/809539575)*J^3 + (86652048/53969305)*J^2 + (-616812/10793861)*J^1 + (-28400400/10793861)*J^0

theorem form_exact (J:ℕ):form (11/2) J 1 0=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fourth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 0 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 0 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 0 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 0 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 0 4=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 0 5=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 0 6=(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)/14144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq0,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq1,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq2,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq3,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq4,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq5,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq6]
  simp only [numerator,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c0,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c1,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c2,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c3,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c4,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c5,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c6]
  ring

theorem actual (u:ℕ) (H:4≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((11/2:ℚ)+1) (2*u-2*1) (4-1) 0=
      numerator (2*u:ℕ)/poch (2*(11/2+(2*u:ℕ)-4)+0) 6:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(11/2:ℚ)) u 1 0 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR1X0
