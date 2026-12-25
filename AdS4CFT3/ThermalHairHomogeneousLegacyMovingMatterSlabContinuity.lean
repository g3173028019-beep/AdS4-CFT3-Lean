import AdS4CFT3.ThermalHairHomogeneousLegacyMovingMetricSlabContinuity
import AdS4CFT3.ThermalHairHomogeneousLegacyMovingMatterSlabPaths

/-! # True translated matter paths from the original moving equilibrium

The canonical horizon section uses the original lapse,
scalar gradient, derivative of the gradient, quartic
force and Hessian. Their regular physical closure cannot
be replaced by arbitrary jointly continuous auxiliary
paths. The actual on-shell family profile limits above
imply the needed sup-norm continuity of each original
closed path and therefore of the entire original chart.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Real
open Polar.Frequency
open scoped Topology

theorem actual_original_moving_canonical_chart_continuity
    {R k d₀ p₀ p₁ l B₀ U₀ δ:ℝ→ℝ} {b γ h a:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (ap:0<a) (gp:0≤γ) (Rc:ContinuousAt R b) (Rb:R b=1)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s))
    (Ends:∀ᶠ s in 𝓝 b,OriginalIndividualTipFluxEnd (R s) γ h s m χ φ)
    (H:∀s,OriginalHorizonLimits R k d₀ p₀ p₁ l B₀ U₀ m χ φ h s)
    (G:∀s,OriginalMetricSlab R k m χ a s):
    JointMatterChartContinuity (fun s=>rebaseMatterChart (R s) a (canonicalSlab (H s) (G s))) b:=by
  have M:=actual_original_moving_metric_slab_continuity ap gp Rc Rb D E Ends G (fun s=>(H s).speed)
  have B:=actual_original_moving_matter_slab_continuity ap gp Rc Rb D E Ends H
  exact moving_actual_canonical_slab_joint_continuity R k d₀ p₀ p₁ l B₀ U₀ (qBFMetricLapse χ)
    (fun s=>legacyArealSpeed (qBFMetricLapse χ s) (qBFMetricBlack m s))
    (fun s=>deriv (qBFFamilySlice φ s)) (fun s r=>qBFQuarticForce h (φ (s,r)))
    (fun s r=>qBFQuarticCurvature h (φ (s,r))) H G M B

#print axioms actual_original_moving_canonical_chart_continuity
end AdS4CFT3.Scalar.Thermal.Homogeneous
