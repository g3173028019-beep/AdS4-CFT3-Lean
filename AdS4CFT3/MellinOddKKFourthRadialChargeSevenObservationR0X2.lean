import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenCoeffBankR0
/-!
# Actual original regular observation at p=7, d=4, r=0, x=2

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(1792/3232491522975)*J^16 + (14336/646498304595)*J^15 + (688384/3232491522975)*J^14 + (-2263808/1077497174325)*J^13 + (-4188128/97954288575)*J^12 + (-1938752/49730638815)*J^11 + (2508560144/1077497174325)*J^10 + (72241232/11185091775)*J^9 + (-15135063781/248653194075)*J^8 + (-12877778724/71833144955)*J^7 + (989206790978/1077497174325)*J^6 + (6130073516176/3232491522975)*J^5 + (-5197761817253/646498304595)*J^4 + (-101078466188/19590857715)*J^3 + (34450595412/1105125307)*J^2 + (-26848810800/1306057181)*J^1

theorem form_exact (J:ℕ):form (11/2) J 0 2=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fourth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 2 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 2 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 2 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 2 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 2 4=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 2 5=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 2 6=(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(2*(J:ℚ) + 27)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 2 7=7*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(2*(J:ℚ) + 27)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 2 8=7*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 11)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(2*(J:ℚ) + 27)*(4*(J:ℚ)^2 + 68*(J:ℚ) + 417)/622336:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq0,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq1,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq2,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq3,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq4,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq5,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq6,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq7,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq8]
  simp only [numerator,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c0,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c1,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c2,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c3,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c4,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c5,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c6,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c7,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c8]
  ring

theorem actual (u:ℕ) (H:4≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((11/2:ℚ)+0) (2*u-2*0) (4-0) 2=
      numerator (2*u:ℕ)/poch (2*(11/2+(2*u:ℕ)-4)+2) 8:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(11/2:ℚ)) u 0 2 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X2
