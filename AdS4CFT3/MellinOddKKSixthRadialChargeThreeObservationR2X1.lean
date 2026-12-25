import AdS4CFT3.MellinOddKKGroupedMarkedSupport
import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR2
/-!
# Actual original regular observation at p=3, d=6, r=2, x=1

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X1
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(1792/3232491522975)*J^16 + (-50176/3232491522975)*J^15 + (1792/248653194075)*J^14 + (11174912/3232491522975)*J^13 + (-81718112/3232491522975)*J^12 + (-67539584/293862865725)*J^11 + (9906650768/3232491522975)*J^10 + (2407819456/3232491522975)*J^9 + (-430495086217/3232491522975)*J^8 + (1326910733596/3232491522975)*J^7 + (429255850982/248653194075)*J^6 + (-35068435035368/3232491522975)*J^5 + (11768010368429/1077497174325)*J^4 + (8901570590556/359165724775)*J^3 + (-2550284344524/71833144955)*J^2 + (-79366659120/14366628991)*J^1 + (48263040/5909761)*J^0

theorem form_exact (J:ℕ):form (7/2) J 2 1=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 1 0=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 1 0 (by decide)
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 1 1=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 1 1 (by decide)
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 1 2=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 1 2 (by decide)
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 1 3=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 1 3 (by decide)
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 1 4=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 1 4 (by decide)
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 1 5=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 1 5 (by decide)
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 1 6=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 1 6 (by decide)
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 1 7=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 1 8=7*(2*(J:ℚ) - 3)*(2*(J:ℚ) - 1)*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 13)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)/622336:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq8]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c8]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+2) (2*u-2*2) (6-2) 1=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+1) 8:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 2 1 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X1
