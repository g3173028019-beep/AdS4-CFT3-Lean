import AdS4CFT3.MellinOddKKSixthAngularShift
import AdS4CFT3.MellinOddKKFifthRadialChargeFiveObservationR1X8
import AdS4CFT3.MellinOddKKGroupedSixthObservation
/-!
# Actual original regular observation at p=3, d=6, r=2, x=8

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X8
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(1792/3232491522975)*J^16 + (-998144/3232491522975)*J^14 + (-6539008/3232491522975)*J^13 + (158602528/3232491522975)*J^12 + (1990504768/3232491522975)*J^11 + (-8468432/14626658475)*J^10 + (-48388687088/1077497174325)*J^9 + (-773816564017/3232491522975)*J^8 + (537824164444/3232491522975)*J^7 + (20347104750686/3232491522975)*J^6 + (84387708864872/3232491522975)*J^5 + (47482112069749/1077497174325)*J^4 + (2568679331932/359165724775)*J^3 + (-451723648572/5525626535)*J^2 + (-1547680225392/14366628991)*J^1 + (-613865226240/14366628991)*J^0

theorem form_exact (J:ℕ):form (7/2) J 2 8=numerator J:=by
  by_cases H:2≤J
  · have E:=MellinOddKKSixthAngularShift.exact_shift (7/2) J 1 8 H
    norm_num only [show (1:ℕ)+1=2 by decide,show (7/2:ℚ)+1=9/2 by norm_num] at E
    rw [E,MellinOddKKFifthRadialChargeFiveObservationR1X8.form_exact]
    simp only [MellinOddKKFifthRadialChargeFiveObservationR1X8.numerator,numerator,Nat.cast_sub H,Nat.cast_ofNat]
    ring
  · rw [MellinOddKKGroupedMarkedObservation.sixth]

    have C0:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 0=
      MellinOddKKFifthRadialChargeFiveCoeffBankR1.c0 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 0=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 1 0 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq0]
    have C1:MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 1=
      MellinOddKKFifthRadialChargeFiveCoeffBankR1.c1 ((J:ℚ)-2):=by
      rw [show MellinOddKKSixthRadialAngularForm.closedCoeff (7/2) J 2 1=
        MellinOddKKFifthRadialAngularForm.closedCoeff (9/2) ((J:ℚ)-2) 1 1 by
          simp only [MellinOddKKSixthRadialAngularForm.closedCoeff,show (7/2:ℚ)+1=9/2 by norm_num],
        MellinOddKKFifthRadialChargeFiveCoeffBankR1.eq1]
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
    simp only [C0,C1,C2,C3,C4,C5,C6,C7,C8,mul_zero,zero_add]
    have S:J=0∨J=1:=by omega
    rcases S with rfl|rfl <;>
      norm_num [MellinOddKKGroupedMarkedObservation.inner,Finset.sum_range_succ,
        Nat.choose,MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,
        Nat.descFactorial_zero,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c0,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c1,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c2,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c3,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c4,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c5,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c6,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c7,MellinOddKKFifthRadialChargeFiveCoeffBankR1.c8,numerator]

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+2) (2*u-2*2) (6-2) 8=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+8) 8:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 2 8 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR2X8
