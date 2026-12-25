import AdS4CFT3.MellinOddKKGroupedMarkedSupport
import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR1
/-!
# Actual original regular observation at p=3, d=6, r=1, x=2

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-7168/261831813360975)*J^20 + (7168/17455454224065)*J^19 + (4367104/471297264049755)*J^18 + (-2743552/17455454224065)*J^17 + (-2578846592/2356486320248775)*J^16 + (11310673024/471297264049755)*J^15 + (240480352/5818484741355)*J^14 + (-875452054624/471297264049755)*J^13 + (304833006436/181268178480675)*J^12 + (704812390156/9241122824505)*J^11 + (-89716582799081/471297264049755)*J^10 + (-148363200194111/94259452809951)*J^9 + (4489694044944346/785495440082925)*J^8 + (6526942878272782/471297264049755)*J^7 + (-2078641789494487/31419817603317)*J^6 + (-2349011980325563/52366362672195)*J^5 + (27424191073898024/87277271120325)*J^4 + (9122913078076/342263808315)*J^3 + (-199516138997392/387898982757)*J^2 + (-40484631040/9946127763)*J^1 + (92927206400/845095823)*J^0

theorem form_exact (J:ℕ):form (7/2) J 1 2=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 2 0=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 2 0 (by decide)
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 2 1=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 2 1 (by decide)
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 2 2=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 2 2 (by decide)
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 2 3=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 2 3 (by decide)
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 2 4=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 2 4 (by decide)
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 2 5=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 2 5 (by decide)
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 2 6=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 2 6 (by decide)
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 2 7=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 1 2 7 (by decide)
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 2 8=7*(2*(J:ℚ) - 1)*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)/164736:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 2 9=7*(2*(J:ℚ) - 1)*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)/36608:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 1 2 10=7*(2*(J:ℚ) - 1)*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(4*(J:ℚ)^2 + 40*(J:ℚ) + 271)/2489344:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq8,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq9,MellinOddKKSixthRadialChargeThreeCoeffBankR1.eq10]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c8,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c9,MellinOddKKSixthRadialChargeThreeCoeffBankR1.c10]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+1) (2*u-2*1) (6-1) 2=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+2) 10:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 1 2 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR1X2
