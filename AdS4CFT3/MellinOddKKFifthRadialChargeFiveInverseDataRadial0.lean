import AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseDataTable
/-! Exact true observation inverse input at original radial shell 0, p=5, d=5. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseData
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (observed)
noncomputable section

theorem obs_exact0 (u x:ℕ) (hu:5≤u) (X:x≤8):
    observed ((9/2:ℚ)+0) (2*u-2*0) (5-0) x=
      obsNum (2*u:ℕ) 0 x/poch (2*(9/2+(2*u:ℕ)-5)+x) (10-2*0):=by
  interval_cases x
  · convert MellinOddKKFifthRadialChargeFiveObservationR0X0.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR0X1.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR0X2.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR0X3.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR0X4.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR0X5.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR0X6.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR0X7.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR0X8.actual u hu using 1 <;> norm_num [obsNum]

#print axioms obs_exact0
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseData
