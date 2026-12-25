import AdS4CFT3.MellinOddKKGroupedMarkedSupport
import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR2
/-!
# Actual original regular observation at p=3, d=6, r=2, x=3

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X3
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(1792/3232491522975)*J^16 + (-7168/646498304595)*J^15 + (-350464/3232491522975)*J^14 + (891392/293862865725)*J^13 + (11523488/3232491522975)*J^12 + (-1017646592/3232491522975)*J^11 + (189576912/359165724775)*J^10 + (49734676256/3232491522975)*J^9 + (-151728419417/3232491522975)*J^8 + (-1154555493076/3232491522975)*J^7 + (4286325981766/3232491522975)*J^6 + (11993558144432/3232491522975)*J^5 + (-41902136816113/3232491522975)*J^4 + (-25613256572164/1077497174325)*J^3 + (2992145836772/71833144955)*J^2 + (1251871153680/14366628991)*J^1 + (26271181440/845095823)*J^0

theorem form_exact (J:ℕ):form (7/2) J 2 3=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 3 0=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 3 0 (by decide)
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 3 1=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 3 1 (by decide)
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 3 2=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 3 2 (by decide)
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 3 3=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 3 3 (by decide)
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 3 4=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 3 4 (by decide)
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 3 5=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 3 6=3*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 3 7=21*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)/9152:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 3 8=7*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(4*(J:ℚ)^2 + 40*(J:ℚ) + 523)/622336:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq8]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c8]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+2) (2*u-2*2) (6-2) 3=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+3) 8:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 2 3 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X3
