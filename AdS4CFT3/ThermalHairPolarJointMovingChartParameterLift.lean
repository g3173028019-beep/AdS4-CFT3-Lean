import AdS4CFT3.ThermalHairPolarMovingCanonicalSlab

/-! Joint physical chart continuity is preserved under a parameter lift,
including a real background parameter paired with arbitrary causal complex
frequency. This does not change the original physical radial paths. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open scoped Topology

variable {X Y:Type*} [TopologicalSpace X] [TopologicalSpace Y] {x0:X} {a:ℝ}

theorem MovingMetricPathContinuity.parameter_comp
    {R k:Y→ℝ} {d s:Y→ℝ→ℝ} {G:∀y,HorizonMetric (R y) (R y+a) (k y) (d y) (s y)}
    {f:X→Y} (P:MovingMetricPathContinuity R k d s G (f x0)) (F:ContinuousAt f x0):
    MovingMetricPathContinuity (R ∘ f) (k ∘ f) (d ∘ f) (s ∘ f) (fun x=>G (f x)) x0:=by
  exact ⟨P.radius.comp F,P.gravity.comp F,P.speed.comp F,P.speedPrime.comp F,P.densitySlope.comp F,P.normalInverse.comp F⟩

theorem JointMatterChartContinuity.parameter_comp
    {K:Type*} [TopologicalSpace K] [CompactSpace K] {H:Y→MatterChart K} {f:X→Y}
    (P:JointMatterChartContinuity H (f x0)) (F:ContinuousAt f x0):
    JointMatterChartContinuity (H ∘ f) x0:=by
  exact ⟨P.radius.comp F,P.invRadius.comp F,P.lapse.comp F,P.speed.comp F,P.redshift.comp F,P.profile.comp F,
    P.potentialSlope.comp F,P.mass.comp F,P.metricMix.comp F⟩

#print axioms MovingMetricPathContinuity.parameter_comp
#print axioms JointMatterChartContinuity.parameter_comp
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
