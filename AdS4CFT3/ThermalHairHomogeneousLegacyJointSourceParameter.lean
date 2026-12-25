import AdS4CFT3.ThermalHairHomogeneousLegacyJointExteriorFrequencyChart
import AdS4CFT3.ThermalHairHomogeneousLegacyJointAbsoluteUVTail

/-! # Original joint source estimates restricted to a physical frequency domain

The actual original exterior geometry depends only on
the genuine nonlinear background. Its physical BF
residual estimate is uniform near any joint
background-frequency point. Pull both assertions
back through continuous maps, including a closed
causal frequency subtype, without assuming any
analytic or joint family outside that physical domain.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular Polar.Frequency Polar.FiniteTransfer Window
open scoped Topology

variable {X:Type*} [TopologicalSpace X] {x0:X}

theorem original_joint_exterior_chart_parameter_comp
    {R:ℝ→ℝ} {b γ lam μ h a:ℝ} {m χ φ:QBFArealChart→ℝ}
    (H:∀s,OriginalQuarticRealExterior R γ lam μ h a m χ φ s)
    (J:JointRayGeometryContinuity (fun s=>(H s).chart) b)
    (s:X→ℝ) (sc:ContinuousAt s x0) (sb:s x0=b):
    JointRayGeometryContinuity (fun x=>(H (s x)).chart) x0:=by
  rw [←sb] at J
  let F:=fun w:X×Ici a=>(s w.1,w.2)
  have L(t:Ici a):Tendsto F (𝓝 (x0,t)) (𝓝 (s x0,t)):=
    ((sc.comp continuous_fst.continuousAt).prodMk continuous_snd.continuousAt).tendsto
  exact ⟨fun t=>(J.lapse t).tendsto.comp (L t),fun t=>(J.speed t).tendsto.comp (L t),
    fun t=>(J.redshift t).tendsto.comp (L t),fun t=>(J.slope t).tendsto.comp (L t),
    fun t=>(J.potential t).tendsto.comp (L t),fun t=>(J.mass t).tendsto.comp (L t)⟩

theorem original_joint_absolute_UV_tail_parameter_comp
    {R δ:ℝ→ℝ} {b γ lam μ h:ℝ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (hp:0≤h) (Rc:ContinuousAt R b)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ u in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom u (δ u))
    (s:X→ℝ) (sc:ContinuousAt s x0) (sb:s x0=b)
    (z:X→ℂ) (Z:ContinuousAt z x0):
    let A:=movingLegacyQuartic R γ lam μ h m χ φ
    ∃M:ℝ,0≤M∧∀ᶠ w:X×ℝ in 𝓝 x0 ×ˢ atTop,∀u:Cell,
      ‖residual (actualGeo (A (s w.1)).d (A (s w.1)).s (A (s w.1)).Z (qBFFamilySlice φ (s w.1)) (A (s w.1)).p h w.2)
        γ lam (z w.1) u‖≤(M/w.2)*‖u‖:=by
  obtain ⟨M,Mp,F⟩:=actual_original_joint_absolute_UV_tail (lam:=lam) (μ:=μ) (z0:=z x0) gp hp Rc D E
  have L:Tendsto (fun x:X=>(s x,z x)) (𝓝 x0) (𝓝 (b,z x0)):=by
    rw [←sb];exact (sc.prodMk Z).tendsto
  have C:Tendsto (fun w:X×ℝ=>((s w.1,z w.1),w.2)) (𝓝 x0 ×ˢ atTop) (𝓝 (b,z x0) ×ˢ atTop):=
    (L.comp tendsto_fst).prodMk tendsto_snd
  exact ⟨M,Mp,C.eventually F⟩

#print axioms original_joint_exterior_chart_parameter_comp
#print axioms original_joint_absolute_UV_tail_parameter_comp
end AdS4CFT3.Scalar.Thermal.Homogeneous
