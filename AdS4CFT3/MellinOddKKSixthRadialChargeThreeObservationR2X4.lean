import AdS4CFT3.MellinOddKKGroupedMarkedSupport
import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR2
/-!
# Actual original regular observation at p=3, d=6, r=2, x=4

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X4
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(1792/3232491522975)*J^16 + (-28672/3232491522975)*J^15 + (-512768/3232491522975)*J^14 + (320768/129299660919)*J^13 + (55897888/3232491522975)*J^12 + (-864316864/3232491522975)*J^11 + (-114397840/129299660919)*J^10 + (1825827184/129299660919)*J^9 + (70685323823/3232491522975)*J^8 + (-1232632923716/3232491522975)*J^7 + (-909456903346/3232491522975)*J^6 + (3273085748792/646498304595)*J^5 + (3561589723349/1077497174325)*J^4 + (-11233623525972/359165724775)*J^3 + (-784408398108/27628132675)*J^2 + (358028791344/5525626535)*J^1 + (62471678976/845095823)*J^0

theorem form_exact (J:ℕ):form (7/2) J 2 4=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 4 0=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 4 0 (by decide)
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 4 1=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 4 1 (by decide)
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 4 2=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 4 2 (by decide)
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 4 3=0:=by
    exact MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 4 3 (by decide)
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 4 4=9*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)/286:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 4 5=45*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)/572:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 4 6=3*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(4*(J:ℚ)^2 + 44*(J:ℚ) + 201)/2288:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 4 7=21*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(4*(J:ℚ)^2 + 44*(J:ℚ) + 141)/4576:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 4 8=7*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(16*(J:ℚ)^4 + 352*(J:ℚ)^3 + 6280*(J:ℚ)^2 + 47784*(J:ℚ) + 120285)/622336:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR2.eq8]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR2.c8]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+2) (2*u-2*2) (6-2) 4=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+4) 8:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 2 4 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X4
