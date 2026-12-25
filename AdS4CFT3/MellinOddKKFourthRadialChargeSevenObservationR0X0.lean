import AdS4CFT3.MellinOddKKGroupedMarkedObservation
import AdS4CFT3.MellinOddKKFourthRadialChargeSevenCoeffBankR0
/-!
# Actual original regular observation at p=7, d=4, r=0, x=0

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X0
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKFourthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(1792/3232491522975)*J^16 + (57344/3232491522975)*J^15 + (234752/3232491522975)*J^14 + (-8201984/3232491522975)*J^13 + (-6575072/359165724775)*J^12 + (163839424/1077497174325)*J^11 + (3677411696/3232491522975)*J^10 + (-16580526032/3232491522975)*J^9 + (-18645206461/646498304595)*J^8 + (1779933596/19127168775)*J^7 + (350657702234/1077497174325)*J^6 + (-295031462376/359165724775)*J^5 + (-297394419/193203725)*J^4 + (218679705468/71833144955)*J^3 + (32946081588/14366628991)*J^2 + (-48309080400/14366628991)*J^1

theorem form_exact (J:ℕ):form (11/2) J 0 0=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.fourth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 0 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 0 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 0 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 0 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 0 4=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 0 5=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 0 6=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 0 7=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (11/2) J 4 0 0 8=7*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 9)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(2*(J:ℚ) + 25)*(2*(J:ℚ) + 27)/622336:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq0,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq1,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq2,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq3,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq4,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq5,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq6,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq7,MellinOddKKFourthRadialChargeSevenCoeffBankR0.eq8]
  simp only [numerator,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c0,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c1,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c2,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c3,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c4,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c5,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c6,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c7,MellinOddKKFourthRadialChargeSevenCoeffBankR0.c8]
  ring

theorem actual (u:ℕ) (H:4≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((11/2:ℚ)+0) (2*u-2*0) (4-0) 0=
      numerator (2*u:ℕ)/poch (2*(11/2+(2*u:ℕ)-4)+0) 8:=by
  have E:=MellinOddKKFourthRadialAngularForm.observation (by norm_num:0<(11/2:ℚ)) u 0 0 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenObservationR0X0
