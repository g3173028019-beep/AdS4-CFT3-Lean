import AdS4CFT3.ThermalHairPolarMovingMetricSlabComponent
import AdS4CFT3.ThermalHairHomogeneousLegacyArealBackgroundSpeed

/-! The original areal physical metric specialization of the exact translated
HorizonMetric component identity. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Frequency
open scoped Topology

abbrev OriginalMetricSlab (R k:ℝ→ℝ) (m χ:QBFArealChart→ℝ) (a:ℝ) (s:ℝ):=
  HorizonMetric (R s) (R s+a) (k s) (qBFMetricLapse χ s)
    (legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s))

end AdS4CFT3.Scalar.Thermal.Homogeneous
