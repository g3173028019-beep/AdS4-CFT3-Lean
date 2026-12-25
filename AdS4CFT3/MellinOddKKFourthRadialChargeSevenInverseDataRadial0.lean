import AdS4CFT3.MellinOddKKFourthRadialChargeSevenInverseDataTable
/-! Exact true observation inverse input at original radial shell 0, p=7, d=4. -/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenInverseData
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (observed)
noncomputable section

theorem obs_exact0 (u x:ℕ) (hu:4≤u) (X:x≤6):
    observed ((11/2:ℚ)+0) (2*u-2*0) (4-0) x=
      obsNum (2*u:ℕ) 0 x/poch (2*(11/2+(2*u:ℕ)-4)+x) (8-2*0):=by
  interval_cases x
  · convert MellinOddKKFourthRadialChargeSevenObservationR0X0.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFourthRadialChargeSevenObservationR0X1.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFourthRadialChargeSevenObservationR0X2.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFourthRadialChargeSevenObservationR0X3.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFourthRadialChargeSevenObservationR0X4.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFourthRadialChargeSevenObservationR0X5.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFourthRadialChargeSevenObservationR0X6.actual u hu using 1 <;> norm_num [obsNum]

#print axioms obs_exact0
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenInverseData
