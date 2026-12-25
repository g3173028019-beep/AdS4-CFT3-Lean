import AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseDataTable
/-! Exact true observation inverse input at original radial shell 0, p=3, d=6. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseData
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (observed)
noncomputable section

theorem obs_exact0 (u x:ℕ) (hu:6≤u) (X:x≤10):
    observed ((7/2:ℚ)+0) (2*u-2*0) (6-0) x=
      obsNum (2*u:ℕ) 0 x/poch (2*(7/2+(2*u:ℕ)-6)+x) (12-2*0):=by
  interval_cases x
  · convert MellinOddKKSixthRadialChargeThreeObservationR0X0.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR0X1.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR0X2.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR0X3.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR0X4.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR0X5.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR0X6.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR0X7.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR0X8.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR0X9.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR0X10.actual u hu using 1 <;> norm_num [obsNum]

#print axioms obs_exact0
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseData
