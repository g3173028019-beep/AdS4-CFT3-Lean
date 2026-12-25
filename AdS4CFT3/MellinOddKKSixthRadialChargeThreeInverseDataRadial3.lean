import AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseDataTable
/-! Exact true observation inverse input at original radial shell 3, p=3, d=6. -/
namespace AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseData
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (observed)
noncomputable section

theorem obs_exact3 (u x:ℕ) (hu:6≤u) (X:x≤6):
    observed ((7/2:ℚ)+3) (2*u-2*3) (6-3) x=
      obsNum (2*u:ℕ) 3 x/poch (2*(7/2+(2*u:ℕ)-6)+x) (12-2*3):=by
  interval_cases x
  · convert MellinOddKKSixthRadialChargeThreeObservationR3X0.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR3X1.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR3X2.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR3X3.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR3X4.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR3X5.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKSixthRadialChargeThreeObservationR3X6.actual u hu using 1 <;> norm_num [obsNum]

#print axioms obs_exact3
end
end AdS4CFT3.MellinOddKKSixthRadialChargeThreeInverseData
