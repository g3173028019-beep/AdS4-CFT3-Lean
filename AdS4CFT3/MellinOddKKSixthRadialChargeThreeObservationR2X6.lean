import AdS4CFT3.MellinOddKKSixthAngularShift
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X6
import AdS4CFT3.MellinOddKKGroupedMarkedSupport
import AdS4CFT3.MellinOddKKGroupedSixthObservation
/-!
# Actual original regular observation at p=3, d=6, r=2, x=6

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X6
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(1792/3232491522975)*J^16 + (-14336/3232491522975)*J^15 + (-788224/3232491522975)*J^14 + (2228992/3232491522975)*J^13 + (9811616/248653194075)*J^12 + (93670336/3232491522975)*J^11 + (-2874057584/1077497174325)*J^10 + (-1805764528/248653194075)*J^9 + (14484538319/190146560175)*J^8 + (1004831124716/3232491522975)*J^7 + (-2602033089914/3232491522975)*J^6 + (-16317968634928/3232491522975)*J^5 + (-1979807091673/3232491522975)*J^4 + (30273823587628/1077497174325)*J^3 + (3033528762452/71833144955)*J^2 + (67237681392/14366628991)*J^1 + (-229946572800/14366628991)*J^0

theorem form_exact (J:ℕ):form (7/2) J 2 6=numerator J:=by
  by_cases H:2≤J
  · have E:=MellinOddKKSixthAngularShift.exact_shift (7/2) J 1 6 H
    norm_num only [show (1:ℕ)+1=2 by decide,show (7/2:ℚ)+1=9/2 by norm_num] at E
    rw [E,MellinOddKKFifthRadialChargeFiveObservationR1X6.form_exact]
    simp only [MellinOddKKFifthRadialChargeFiveObservationR1X6.numerator,numerator,Nat.cast_sub H,Nat.cast_ofNat]
    ring
  · rw [MellinOddKKGroupedMarkedObservation.sixth]
    have Z0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 6 0=0:=
      MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 6 0 (by decide)
    have Z1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 2 6 1=0:=
      MellinOddKKGroupedMarkedObservation.inner_zero (7/2) J 6 2 6 1 (by decide)
    have C2:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 2=
      MellinOddKKFifthRadialChargeFiveCoeffBankR1.c2 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 2=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 1 2 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq2]
    have C3:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 3=
      MellinOddKKFifthRadialChargeFiveCoeffBankR1.c3 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 3=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 1 3 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq3]
    have C4:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 4=
      MellinOddKKFifthRadialChargeFiveCoeffBankR1.c4 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 4=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 1 4 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq4]
    have C5:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 5=
      MellinOddKKFifthRadialChargeFiveCoeffBankR1.c5 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 5=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 1 5 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq5]
    have C6:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 6=
      MellinOddKKFifthRadialChargeFiveCoeffBankR1.c6 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 6=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 1 6 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq6]
    have C7:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 7=
      MellinOddKKFifthRadialChargeFiveCoeffBankR1.c7 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 7=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 1 7 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq7]
    have C8:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 8=
      MellinOddKKFifthRadialChargeFiveCoeffBankR1.c8 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 8=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 1 8 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq8]
    norm_num only [sum_range_succ,sum_range_zero,zero_add]
    simp only [Z0,Z1,C2,C3,C4,C5,C6,C7,C8,mul_zero,zero_add]
    have S:J=0∨J=1:=by omega
    rcases S with rfl|rfl <;>
      norm_num [MellinOddKKGroupedMarkedObservation.inner,Finset.sum_range_succ,
        Nat.choose,MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,
        Nat.descFactorial_zero,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c2,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c3,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c4,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c5,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c6,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c7,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c8,numerator]

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+2) (2*u-2*2) (6-2) 6=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+6) 8:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 2 6 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X6
