import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenCoeffBankR1
/-!
# Actual original regular observation at p=7, d=4, r=1, x=3

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR1X3
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-64/2428618725)*J^12 + (-512/809539575)*J^11 + (12176/12143093625)*J^10 + (469072/4047697875)*J^9 + (1932812/4047697875)*J^8 + (-7275816/1349232625)*J^7 + (-333415321/12143093625)*J^6 + (450996853/4047697875)*J^5 + (6138953359/12143093625)*J^4 + (-5060873917/4047697875)*J^3 + (-821281754/269846525)*J^2 + (366954168/53969305)*J^1 + (-8743680/10793861)*J^0

theorem form_exact (J:ℕ):form (11/2) J 1 3=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fourth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 3 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 3 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 3 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 3 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 3 4=3*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)/520:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 3 5=3*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)/208:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 1 3 6=(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(4*(J:ℚ)^2 + 68*(J:ℚ) + 597)/14144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq0,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq1,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq2,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq3,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq4,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq5,MellinOddKKFourthRadialChargeSevenCoeffBankR1.eq6]
  simp only [numerator,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c0,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c1,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c2,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c3,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c4,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c5,MellinOddKKFourthRadialChargeSevenCoeffBankR1.c6]
  ring

theorem actual (u:ℕ) (H:4≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((11/2:ℚ)+1) (2*u-2*1) (4-1) 3=
      numerator (2*u:ℕ)/poch (2*(11/2+(2*u:ℕ)-4)+3) 6:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(11/2:ℚ)) u 1 3 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR1X3
