import AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseDataTable
/-! Exact true observation inverse input at original radial shell 1, p=5, d=5. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseData
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (observed)
noncomputable section

theorem obs_exact1 (u x:ℕ) (hu:5≤u) (X:x≤8):
    observed ((9/2:ℚ)+1) (2*u-2*1) (5-1) x=
      obsNum (2*u:ℕ) 1 x/poch (2*(9/2+(2*u:ℕ)-5)+x) (10-2*1):=by
  interval_cases x
  · convert MellinOddKKFifthRadialChargeFiveObservationR1X0.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR1X1.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR1X2.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR1X3.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR1X4.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR1X5.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR1X6.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR1X7.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR1X8.actual u hu using 1 <;> norm_num [obsNum]

#print axioms obs_exact1
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseData
