import AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseDataTable
/-! Exact true observation inverse input at original radial shell 2, p=3, d=6. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseData
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (observed)
noncomputable section

theorem obs_exact2 (u x:ℕ) (hu:6≤u) (X:x≤8):
    observed ((7/2:ℚ)+2) (2*u-2*2) (6-2) x=
      obsNum (2*u:ℕ) 2 x/poch (2*(7/2+(2*u:ℕ)-6)+x) (12-2*2):=by
  interval_cases x
  · convert MellinOddKKSixthRadialChargeThreeObservationR2X0.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR2X1.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR2X2.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR2X3.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR2X4.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR2X5.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR2X6.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR2X7.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR2X8.actual u hu using 1 <;> norm_num [obsNum]

#print axioms obs_exact2
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseData
