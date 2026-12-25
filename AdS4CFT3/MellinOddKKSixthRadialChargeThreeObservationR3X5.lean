import AdS4CFT3.MellinOddKKSixthAngularShift
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR2X5
import AdS4CFT3.MellinOddKKGroupedMarkedSupport
import AdS4CFT3.MellinOddKKGroupedSixthObservation
/-!
# Actual original regular observation at p=3, d=6, r=3, x=5

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR3X5
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(-64/2428618725)*J^12 + (128/269846525)*J^11 + (13072/2428618725)*J^10 + (-72368/809539575)*J^9 + (-381284/809539575)*J^8 + (1436544/269846525)*J^7 + (46378471/2428618725)*J^6 + (-29563533/269846525)*J^5 + (-58655023/186816825)*J^4 + (297344459/809539575)*J^3 + (341995648/269846525)*J^2 + (193648764/269846525)*J^1 + (329616/3174665)*J^0

theorem form_exact (J:ℕ):form (7/2) J 3 5=numerator J:=by
  by_cases H:2≤J
  · have E:=MellinOddKKSixthAngularShift.exact_shift (7/2) J 2 5 H
    norm_num only [show (2:ℕ)+1=3 by decide,show (7/2:ℚ)+1=9/2 by norm_num] at E
    rw [E,MellinOddKKFifthRadialChargeFiveObservationR2X5.form_exact]
    simp only [MellinOddKKFifthRadialChargeFiveObservationR2X5.numerator,numerator,Nat.cast_sub H,Nat.cast_ofNat]
    ring
  · rw [MellinOddKKGroupedMarkedObservation.sixth]
    have Z0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 3 5 0=0:=
      MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 3 5 0 (by decide)
    have C1:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 3 1=
      MellinOddKKFifthRadialChargeFiveCoeffBankR2.c1 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 3 1=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 2 1 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq1]
    have C2:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 3 2=
      MellinOddKKFifthRadialChargeFiveCoeffBankR2.c2 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 3 2=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 2 2 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq2]
    have C3:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 3 3=
      MellinOddKKFifthRadialChargeFiveCoeffBankR2.c3 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 3 3=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 2 3 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq3]
    have C4:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 3 4=
      MellinOddKKFifthRadialChargeFiveCoeffBankR2.c4 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 3 4=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 2 4 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq4]
    have C5:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 3 5=
      MellinOddKKFifthRadialChargeFiveCoeffBankR2.c5 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 3 5=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 2 5 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq5]
    have C6:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 3 6=
      MellinOddKKFifthRadialChargeFiveCoeffBankR2.c6 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 3 6=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 2 6 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR2.eq6]
    norm_num only [sum_range_succ,sum_range_zero,zero_add]
    simp only [Z0,C1,C2,C3,C4,C5,C6,mul_zero,zero_add]
    have S:J=0∨J=1:=by omega
    rcases S with rfl|rfl <;>
      norm_num [MellinOddKKGroupedMarkedObservation.inner,Finset.sum_range_succ,
        Nat.choose,MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,
        Nat.descFactorial_zero,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c1,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c2,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c3,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c4,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c5,MellinOddKKFifthRadialChargeFiveCoeffBankR2.c6,numerator]

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+3) (2*u-2*3) (6-3) 5=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+5) 6:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 3 5 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR3X5
