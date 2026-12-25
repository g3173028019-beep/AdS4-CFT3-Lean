import AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseDataTable
/-! Exact true observation inverse input at original radial shell 2, p=5, d=5. -/
namespace AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseData
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKPrunedShellNormalizedReadout (observed)
noncomputable section

theorem obs_exact2 (u x:ℕ) (hu:5≤u) (X:x≤6):
    observed ((9/2:ℚ)+2) (2*u-2*2) (5-2) x=
      obsNum (2*u:ℕ) 2 x/poch (2*(9/2+(2*u:ℕ)-5)+x) (10-2*2):=by
  interval_cases x
  · convert MellinOddKKFifthRadialChargeFiveObservationR2X0.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR2X1.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR2X2.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR2X3.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR2X4.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR2X5.actual u hu using 1 <;> norm_num [obsNum]
  · convert MellinOddKKFifthRadialChargeFiveObservationR2X6.actual u hu using 1 <;> norm_num [obsNum]

#print axioms obs_exact2
end
end AdS4CFT3.MellinOddKKFifthRadialChargeFiveInverseData
