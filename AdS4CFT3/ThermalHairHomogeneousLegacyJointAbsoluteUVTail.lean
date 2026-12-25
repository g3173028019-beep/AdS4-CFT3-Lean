import AdS4CFT3.ThermalHairHomogeneousLegacyJointUVOperatorEnvelope
import AdS4CFT3.ThermalHairPolarJointUVWindowConstruction

/-! True original-family common absolute radial UV tail on the joint parameter-frequency product. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale Polar.Flux.DynamicChart.UVScale.Angular Polar.Frequency Polar.FiniteTransfer Window
open scoped Topology

theorem actual_original_joint_absolute_UV_tail
    {R δ:ℝ→ℝ} {b γ lam μ h:ℝ} {z0:ℂ} {m χ φ mom:QBFArealChart→ℝ}
    (gp:0≤γ) (hp:0≤h) (Rc:ContinuousAt R b)
    (D:Tendsto δ (𝓝 b) (𝓝 0))
    (E:∀ᶠ s in 𝓝 b,ActualQuarticWeightedEnvelope R γ h m χ φ mom s (δ s)):
    let A:=movingLegacyQuartic R γ lam μ h m χ φ
    ∃M:ℝ,0≤M∧∀ᶠ w:(ℝ × ℂ) × ℝ in 𝓝 (b,z0) ×ˢ atTop,∀u:Cell,
      ‖residual (actualGeo (A w.1.1).d (A w.1.1).s (A w.1.1).Z (qBFFamilySlice φ w.1.1) (A w.1.1).p h w.2)
        γ lam w.1.2 u‖≤(M/w.2)*‖u‖:=by
  dsimp only
  let A:=movingLegacyQuartic R γ lam μ h m χ φ
  obtain ⟨M,Mp,F⟩:=original_quartic_joint_UV_frequency_coefficient_envelope (lam:=lam) (μ:=μ) gp hp Rc D E (‖z0‖+1)
  let L:=𝓝 (b,z0) ×ˢ (atTop:Filter ℝ)
  have B:Tendsto (fun w:(ℝ × ℂ) × ℝ=>(w.1.1,w.2)) L (𝓝 b ×ˢ atTop):=
    ((continuous_fst.continuousAt.tendsto:Tendsto (Prod.fst:ℝ × ℂ →ℝ) (𝓝 (b,z0)) (𝓝 b)).comp tendsto_fst).prodMk tendsto_snd
  have Z:Tendsto (fun w:(ℝ × ℂ) × ℝ=>w.1.2) L (𝓝 z0):=
    (continuous_snd.continuousAt.tendsto:Tendsto (Prod.snd:ℝ × ℂ →ℂ) (𝓝 (b,z0)) (𝓝 z0)).comp tendsto_fst
  have Q:∀ᶠ w:(ℝ × ℂ) × ℝ in L,∀u:Cell,
      ‖residual (actualGeo (A w.1.1).d (A w.1.1).s (A w.1.1).Z (qBFFamilySlice φ w.1.1) (A w.1.1).p h (R w.1.1+w.2))
        γ lam w.1.2 u‖≤(M/(R w.1.1+w.2))*‖u‖:=by
    filter_upwards [B.eventually F,Z.norm.eventually (Iio_mem_nhds (lt_add_one ‖z0‖))] with w h hz
    exact h w.1.2 hz.le
  exact ⟨M,Mp,moving_to_absolute_UV_tail (fun x:ℝ × ℂ =>R x.1) (Rc.comp continuous_fst.continuousAt) Q⟩

#print axioms actual_original_joint_absolute_UV_tail

end AdS4CFT3.Scalar.Thermal.Homogeneous
