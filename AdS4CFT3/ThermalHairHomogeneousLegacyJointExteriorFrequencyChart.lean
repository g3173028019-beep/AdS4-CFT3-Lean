import AdS4CFT3.ThermalHairHomogeneousLegacyJointActualExteriorChart

/-! Exact lifting of the old real exterior chart to background × frequency. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular Polar.Frequency Polar.FiniteTransfer Window
open scoped Topology

theorem joint_original_exterior_chart_with_frequency
    {R:ℝ→ℝ} {b γ lam μ h a:ℝ} {z0:ℂ} {m χ φ:QBFArealChart→ℝ}
    (H:∀s,OriginalQuarticRealExterior R γ lam μ h a m χ φ s)
    (J:JointRayGeometryContinuity (fun s=>(H s).chart) b):
    JointRayGeometryContinuity (fun x:ℝ × ℂ =>(H x.1).chart) (b,z0):=by
  let F:=fun w:(ℝ × ℂ) × Ici a=>(w.1.1,w.2)
  have C:Continuous F:=(continuous_fst.comp continuous_fst).prodMk continuous_snd
  have L(t:Ici a):Tendsto F (𝓝 ((b,z0),t)) (𝓝 (b,t)):=C.continuousAt.tendsto
  exact ⟨fun t=>(J.lapse t).tendsto.comp (L t),fun t=>(J.speed t).tendsto.comp (L t),
    fun t=>(J.redshift t).tendsto.comp (L t),fun t=>(J.slope t).tendsto.comp (L t),
    fun t=>(J.potential t).tendsto.comp (L t),fun t=>(J.mass t).tendsto.comp (L t)⟩

#print axioms joint_original_exterior_chart_with_frequency

end AdS4CFT3.Scalar.Thermal.Homogeneous
