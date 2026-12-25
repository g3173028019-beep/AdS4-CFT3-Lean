import AdS4CFT3.ThermalHairHomogeneousStaticBFProfileDerivative

/-! # The differentiable compact renormalized energy profile gives an ordinary energy derivative

A genuine compact UV profile for the already renormalized cutoff
energy, differentiable in the compact continuous-function norm,
permits evaluation at the UV endpoint. The actual finite-radius
energy and its fixed-radius parameter derivative both converge
to the corresponding UV values. The argument uses continuous
linear evaluation, not pointwise differentiation of a convergent
family of cutoff energies. This is the precise missing local
analytic premise for the nonlinear first law.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

theorem actual_compact_cutoff_profile_variation
    {K:Type*} [TopologicalSpace K] [CompactSpace K]
    {t:ℝ} {E:ℝ→ℝ→ℂ} {Q:ℝ→C(K,ℂ)} {Q1:C(K,ℂ)}
    {x:ℝ→K} {uv:K}
    (U:Tendsto x atTop (𝓝 uv)) (D:HasDerivAt Q Q1 t)
    (H:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,E s r=Q s (x r)):
    HasDerivAt (fun s=>Q s uv) (Q1 uv) t∧
      Tendsto (E t) atTop (𝓝 (Q t uv))∧
      Tendsto (fun r=>deriv (fun s=>E s r) t) atTop (𝓝 (Q1 uv)):=by
  refine ⟨fixed_BF_profile_evaluation_jet D uv,?_,?_⟩
  · apply ((Q t).continuous.continuousAt.tendsto.comp U).congr'
    filter_upwards [H] with r hr
    exact hr.self_of_nhds.symm
  · apply (Q1.continuous.continuousAt.tendsto.comp U).congr'
    filter_upwards [H] with r hr
    exact ((fixed_BF_profile_evaluation_jet D (x r)).congr_of_eventuallyEq hr).deriv.symm

#print axioms actual_compact_cutoff_profile_variation
end AdS4CFT3.Scalar.Thermal.Homogeneous
