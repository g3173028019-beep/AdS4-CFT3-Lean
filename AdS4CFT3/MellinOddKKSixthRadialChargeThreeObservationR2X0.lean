import AdS4CFT3.MellinOddKKSixthAngularShift
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X0
import AdS4CFT3.MellinOddKKGroupedMarkedSupport
import AdS4CFT3.MellinOddKKGroupedSixthObservation
/-!
# Actual original regular observation at p=3, d=6, r=2, x=0

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X0
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(1792/3232491522975)*J^16 + (-57344/3232491522975)*J^15 + (234752/3232491522975)*J^14 + (10764544/3232491522975)*J^13 + (-125802208/3232491522975)*J^12 + (-349936832/3232491522975)*J^11 + (4096298192/1077497174325)*J^10 + (-40792149328/3232491522975)*J^9 + (-75065282173/646498304595)*J^8 + (228164466572/248653194075)*J^7 + (-2186157869378/3232491522975)*J^6 + (-45740013388216/3232491522975)*J^5 + (1339756215217/22604835825)*J^4 + (-6567192235828/71833144955)*J^3 + (569943742788/14366628991)*J^2 + (340859898960/14366628991)*J^1 + (-80438400/5909761)*J^0

theorem form_exact (J:ℕ):form (7/2) J 2 0=numerator J:=by
  by_cases H:2≤J
  · have E:=MellinOddKKSixthAngularShift.exact_shift (7/2) J 1 0 H
    norm_num only [show (1:ℕ)+1=2 by decide,show (7/2:ℚ)+1=9/2 by norm_num] at E
    rw [E,MellinOddKKFifthRadialChargeFiveObservationR1X0.form_exact]
    simp only [MellinOddKKFifthRadialChargeFiveObservationR1X0.numerator,numerator,Nat.cast_sub H,Nat.cast_ofNat]
    ring
  · rw [MellinOddKKGroupedMarkedObservation.sixth]
    have Z0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 0 0=0:=
      MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 0 0 (by decide)
    have Z1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 0 1=0:=
      MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 0 1 (by decide)
    have Z2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 0 2=0:=
      MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 0 2 (by decide)
    have Z3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 0 3=0:=
      MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 0 3 (by decide)
    have Z4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 0 4=0:=
      MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 0 4 (by decide)
    have Z5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 0 5=0:=
      MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 0 5 (by decide)
    have Z6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 0 6=0:=
      MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 0 6 (by decide)
    have Z7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 0 7=0:=
      MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 0 7 (by decide)
    have C:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 8=
      MellinOddKKFifthRadialChargeFiveCoeffBankR1.c8 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 8=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 1 8 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq8]
    norm_num only [sum_range_succ,sum_range_zero,zero_add]
    simp only [Z0,Z1,Z2,Z3,Z4,Z5,Z6,Z7,mul_zero,zero_add,
      C]
    have S:J=0∨J=1:=by omega
    rcases S with rfl|rfl <;>
      norm_num [MellinOddKKGroupedMarkedObservation.inner,Finset.sum_range_succ,
        Nat.choose,MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,
        Nat.descFactorial_zero,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c8,numerator]

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+2) (2*u-2*2) (6-2) 0=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+0) 8:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 2 0 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X0
