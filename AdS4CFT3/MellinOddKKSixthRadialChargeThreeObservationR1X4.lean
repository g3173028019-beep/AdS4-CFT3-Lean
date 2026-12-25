import AdS4CFT3.MellinOddKKGroupedMarkedSupport
import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR1
/-!
# Actual original regular observation at p=3, d=6, r=1, x=4

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X4
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-7168/261831813360975)*J^20 + (7168/52366362672195)*J^19 + (120064/9241122824505)*J^18 + (-5911808/157099088016585)*J^17 + (-1874733184/785495440082925)*J^16 + (60166016/14281735274235)*J^15 + (35264077216/157099088016585)*J^14 + (-42425829536/157099088016585)*J^13 + (-3148451639308/261831813360975)*J^12 + (103143521764/9241122824505)*J^11 + (5459579418979/14281735274235)*J^10 + (-46231779863329/157099088016585)*J^9 + (-5699606302874084/785495440082925)*J^8 + (13102392812006/2856347054847)*J^7 + (12710810081977237/157099088016585)*J^6 + (-2074660334083459/52366362672195)*J^5 + (-44098810046123006/87277271120325)*J^4 + (340145151132892/1939494913785)*J^3 + (615594356847848/387898982757)*J^2 + (-41100276894880/129299660919)*J^1 + (-4783498854400/2535287469)*J^0

theorem form_exact (J:ℕ):form (7/2) J 1 4=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 4 0=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 4 0 (by decide)
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 4 1=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 4 1 (by decide)
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 4 2=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 4 2 (by decide)
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 4 3=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 4 3 (by decide)
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 4 4=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 4 4 (by decide)
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 4 5=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 4 5 (by decide)
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 4 6=5*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)/1144:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 4 7=35*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 4 8=7*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(4*(J:ℚ)^2 + 48*(J:ℚ) + 263)/27456:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 4 9=21*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(4*(J:ℚ)^2 + 48*(J:ℚ) + 183)/18304:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 4 10=7*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(16*(J:ℚ)^4 + 384*(J:ℚ)^3 + 7736*(J:ℚ)^2 + 65184*(J:ℚ) + 193905)/2489344:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq8,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq9,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq10]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c8,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c9,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c10]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+1) (2*u-2*1) (6-1) 4=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+4) 10:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 1 4 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X4
