import AdS4CFT3.MellinOddKKGroupedSixthObservation
import AdS4CFT3.MellinOddKKSixthRadialChargeThreeCoeffBankR0
/-!
# Actual original regular observation at p=3, d=6, r=0, x=2

Explicitly use the original marked Newton coefficients and the
finite beta moments at this new physical charge. Their factored
polynomial sum is exact at every regular spin, not a fit.
-/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X2
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKSixthRadialAngularForm (form)
noncomputable section

def numerator (J:ℚ):ℚ:=(4096/1166341714062525)*J^24 + (-23750656/12829758854687775)*J^22 + (124928/475176253877325)*J^21 + (5159919872/12829758854687775)*J^20 + (-53087744/285105752326395)*J^19 + (-607531933696/12829758854687775)*J^18 + (6382474496/158392084625775)*J^17 + (42528154952912/12829758854687775)*J^16 + (-35313765824/8639568252315)*J^15 + (-1819405207223176/12829758854687775)*J^14 + (314524072393304/1425528761631975)*J^13 + (47096142595021847/12829758854687775)*J^12 + (-3177120711910/487360260387)*J^11 + (-709879517281021561/12829758854687775)*J^10 + (776421845571826/7542480220275)*J^9 + (5851666907630906177/12829758854687775)*J^8 + (-235459365737995898/285105752326395)*J^7 + (-123763538424559399/67882321982475)*J^6 + (474001952517611926/158392084625775)*J^5 + (47565012751347684/17599120513975)*J^4 + (-1879907807759848/502832014685)*J^3 + (-8169392408480/14366628991)*J^2 + (642384126720/845095823)*J^1

theorem form_exact (J:ℕ):form (7/2) J 0 2=numerator J:=by
  rw [MellinOddKKGroupedMarkedObservation.sixth]
  have I0:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 2 0=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I1:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 2 1=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I2:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 2 2=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I3:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 2 3=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I4:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 2 4=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I5:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 2 5=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I6:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 2 6=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I7:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 2 7=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I8:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 2 8=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I9:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 2 9=0:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I10:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 2 10=(2*(J:ℚ) - 1)*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)/73216:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I11:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 2 11=(2*(J:ℚ) - 1)*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)/13312:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  have I12:MellinOddKKGroupedMarkedObservation.inner (7/2) J 6 0 2 12=(2*(J:ℚ) - 1)*(2*(J:ℚ) + 1)*(2*(J:ℚ) + 3)*(2*(J:ℚ) + 5)*(2*(J:ℚ) + 7)*(2*(J:ℚ) + 15)*(2*(J:ℚ) + 17)*(2*(J:ℚ) + 19)*(2*(J:ℚ) + 21)*(2*(J:ℚ) + 23)*(4*(J:ℚ)^2 + 44*(J:ℚ) + 333)/905216:=by
    norm_num [MellinOddKKGroupedMarkedObservation.inner,sum_range_succ,Nat.choose,
      MellinOddKKDirichletNodeFunctional.B,poch,Nat.descFactorial_succ,Nat.descFactorial_zero] <;> ring
  norm_num only [sum_range_succ,sum_range_zero,zero_add]
  simp only [I0,I1,I2,I3,I4,I5,I6,I7,I8,I9,I10,I11,I12,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq0,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq1,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq2,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq3,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq4,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq5,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq6,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq7,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq8,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq9,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq10,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq11,MellinOddKKSixthRadialChargeThreeCoeffBankR0.eq12]
  simp only [numerator,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c0,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c1,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c2,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c3,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c4,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c5,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c6,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c7,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c8,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c9,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c10,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c11,MellinOddKKSixthRadialChargeThreeCoeffBankR0.c12]
  ring

theorem actual (u:ℕ) (H:6≤u):
    MellinOddKKPrunedShellNormalizedReadout.observed ((7/2:ℚ)+0) (2*u-2*0) (6-0) 2=
      numerator (2*u:ℕ)/poch (2*(7/2+(2*u:ℕ)-6)+2) 12:=by
  have E:=MellinOddKKSixthRadialAngularForm.observation (by norm_num:0<(7/2:ℚ)) u 0 2 H (by decide)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at E ⊢
  rw [E,form_exact]

#print axioms actual
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeObservationR0X2
