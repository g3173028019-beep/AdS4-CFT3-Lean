import AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseDataTable
/-! Exact true observation inverse input at original radial shell 1, p=3, d=6. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseData
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (observed)
noncomputable section

theorem obs_exact1 (u x:ℕ) (hu:6≤u) (X:x≤10):
    observed ((7/2:ℚ)+1) (2*u-2*1) (6-1) x=
      obsNum (2*u:ℕ) 1 x/poch (2*(7/2+(2*u:ℕ)-6)+x) (12-2*1):=by
  interval_cases x
  · convert MellinOddKKSixthRadialChargeThreeObservationR1X0.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR1X1.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR1X2.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR1X3.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR1X4.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR1X5.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR1X6.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR1X7.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR1X8.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR1X9.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR1X10.actual u hu using 1 <;> norm_num [obsNum]

#print axioms obs_exact1
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseData
