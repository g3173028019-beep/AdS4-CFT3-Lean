import AdS4CFT3.MellinOddKKGroupedMarkedSupport
import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR2
/-!
# Actual original regular observation at p=3, d=6, r=2, x=2

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(1792/3232491522975)*J^16 + (-14336/1077497174325)*J^15 + (-15616/293862865725)*J^14 + (10856192/3232491522975)*J^13 + (-35160032/3232491522975)*J^12 + (-971770688/3232491522975)*J^11 + (364305712/190146560175)*J^10 + (3799747664/359165724775)*J^9 + (-341030378977/3232491522975)*J^8 + (-40169211556/646498304595)*J^7 + (1469698995262/646498304595)*J^6 + (-9464947229248/3232491522975)*J^5 + (-15645965658611/1077497174325)*J^4 + (597888576924/32651429525)*J^3 + (102516754476/2511648425)*J^2 + (-315626166576/71833144955)*J^1 + (-7886180736/845095823)*J^0

theorem form_exact (J:ℕ):form (7/2) J 2 2=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 2 0=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 2 0 (by decide)
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 2 1=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 2 1 (by decide)
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 2 2=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 2 2 (by decide)
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 2 3=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 2 3 (by decide)
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 2 4=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 2 4 (by decide)
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 2 5=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 2 5 (by decide)
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 2 6=(2*(J:ℚ) - 1)*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 2 7=7*(2*(J:ℚ) - 1)*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 2 8=7*(2*(J:ℚ) - 1)*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(4*(J:ℚ)^2 + 36*(J:ℚ) + 209)/622336:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq8]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c8]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+2) (2*u-2*2) (6-2) 2=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+2) 8:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 2 2 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X2
