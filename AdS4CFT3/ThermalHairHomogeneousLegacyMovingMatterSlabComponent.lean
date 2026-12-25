import AdS4CFT3.ThermalHairPolarMovingMatterSlabComponent
import AdS4CFT3.ThermalHairHomogeneousLegacyArealBackgroundSpeed

/-! Original quartic specialization of the exact physical horizon limits. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Polar.Frequency

abbrev OriginalHorizonLimits (R k d₀ p₀ p₁ l B₀ U₀:ℝ→ℝ) (m χ φ:QBFArealChart→ℝ) (h s:ℝ):=
  HorizonLimits (R s) (k s) (d₀ s) (p₀ s) (p₁ s) (l s) (B₀ s) (U₀ s)
    (qBFMetricLapse χ s) (legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s))
    (deriv (qBFFamilySlice φ s)) (fun r=>qBFQuarticForce h (φ (s,r))) (fun r=>qBFQuarticCurvature h (φ (s,r)))

end AdS4CFT3.Scalar.Thermal.Homogeneous
