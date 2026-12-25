import AdS4CFT3.ThermalHairHomogeneousStaticArealChartFirstJets
import AdS4CFT3.ThermalHairHomogeneousStaticCutoffEnergy
import AdS4CFT3.ThermalHairHomogeneousStaticEnergyCompactProfile

/-! # The actual nonlinear family cutoff energy differentiates to the physical cutoff variation

Use the true nonlinear areal blackening F(s,r) and scalar φ(s,r)
in the literal renormalized finite cutoff expression. Their
ordinary fixed-radius parameter jets are the same original metric
and scalar tangent fields. If the finite-limit cutoff energy is
represented by a differentiable continuous compact UV profile,
the ordinary derivative of the nonlinear renormalized energy
is therefore the previously proved true radial cutoff differential.
No extra thermodynamic integration is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

namespace StaticArealFamily
variable {R t:ℝ} {γ K:ℂ} (A:StaticArealFamily R t γ K)

def actualFamilyCutoffEnergy (P:PhysicalWeylProblem) (s r:ℝ):ℂ:=
  actualStaticCutoffEnergy P.mu P.g r (A.blackening s r) (A.scalar s r)

theorem JointRegularChart.actual_energy_cutoff_jet (H:A.JointRegularChart)
    (P:PhysicalWeylProblem) {r:ℝ} (hr:R<r):
    HasDerivAt (fun s=>A.actualFamilyCutoffEnergy P s r)
      (actualStaticCutoffEnergyVariation P (A.scalar t) A.fixedParamBlack A.fixedParamScalar r) t:=
  actual_static_cutoff_energy_tangent P.mu P.g r (H.actual_blackJet A hr) (H.actual_scalarJet A hr)

theorem JointRegularChart.actual_nonlinear_energy_derivative_from_cutoff
    (H:A.JointRegularChart) (P:PhysicalWeylProblem)
    {K0:Type*} [TopologicalSpace K0] [CompactSpace K0]
    {Q:ℝ→C(K0,ℂ)} {Q1:C(K0,ℂ)} {x:ℝ→K0} {uv:K0} {L:ℂ}
    (U:Tendsto x atTop (𝓝 uv)) (D:HasDerivAt Q Q1 t)
    (E:∀ᶠ r in atTop,∀ᶠ s in 𝓝 t,A.actualFamilyCutoffEnergy P s r=Q s (x r))
    (T:Tendsto (actualStaticCutoffEnergyVariation P (A.scalar t) A.fixedParamBlack A.fixedParamScalar)
      atTop (𝓝 L)):
    HasDerivAt (fun s=>Q s uv) L t∧
      Tendsto (A.actualFamilyCutoffEnergy P t) atTop (𝓝 (Q t uv)):=by
  obtain ⟨d,l,q⟩:=actual_compact_cutoff_profile_variation U D E
  have V:Tendsto (actualStaticCutoffEnergyVariation P (A.scalar t) A.fixedParamBlack A.fixedParamScalar)
      atTop (𝓝 (Q1 uv)):=by
    apply q.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    exact (H.actual_energy_cutoff_jet A P hr).deriv
  exact ⟨d.congr_deriv (tendsto_nhds_unique V T),l⟩

end StaticArealFamily

#print axioms StaticArealFamily.JointRegularChart.actual_nonlinear_energy_derivative_from_cutoff
end AdS4CFT3.Scalar.Thermal.Homogeneous
