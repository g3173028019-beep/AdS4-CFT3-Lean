import AdS4CFT3.MellinOddKKFourthRadialChargeSevenInverseDataTable
/-! Exact true observation inverse input at original radial shell 1, p=7, d=4. -/
namespace AdS4CFT3.MellinOddKKFourthRadialChargeSevenInverseData
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (observed)
noncomputable section

theorem obs_exact1 (u x:ℕ) (hu:4≤u) (X:x≤6):
    observed ((11/2:ℚ)+1) (2*u-2*1) (4-1) x=
      obsNum (2*u:ℕ) 1 x/poch (2*(11/2+(2*u:ℕ)-4)+x) (8-2*1):=by
  interval_cases x
  · convert MellinOddKKFourthRadialChargeSevenObservationR1X0.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFourthRadialChargeSevenObservationR1X1.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFourthRadialChargeSevenObservationR1X2.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFourthRadialChargeSevenObservationR1X3.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFourthRadialChargeSevenObservationR1X4.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFourthRadialChargeSevenObservationR1X5.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFourthRadialChargeSevenObservationR1X6.actual u hu using 1 <;> norm_num [obsNum]

#print axioms obs_exact1
end
end AdS4CFT3.MellinOddKKFourthRadialChargeSevenInverseData
