import AdS4CFT3.ThermalHairThermalJacobiReference
import AdS4CFT3.ThermalHairJostBoundaryAbsorption

/-!
# The original nonlinear thermal Jacobi branch supplies the BF scattering basis

At every sufficiently small nonzero hair and γ≠0 the exact old branch
already has its nodeless zero mode with nonvanishing BF coefficient.
The remaining hypothesis here is only the infalling optical clock and
its nonextremal horizon behavior, not an unknown static or dynamic
boundary profile. Surface gravity later discharges precisely this input.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

theorem actual_ordered_BF_from_optics {γ : ℝ} (y : γ≠0) (g : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,∀ {k U0 : ℝ} {τ : ℝ→ℝ},
      ∀ G : Jost.Background (qTR g γ a) k U0
        (fun r=>qThermalHessianD g γ a r*qThermalHessianF g γ a r) (qThermalHessianU g γ a) τ,
      ∀ μ : ℝ,0<μ →
      let A:=qJostSource G (qThermalNeutral g γ a) (qLevelTrace 1 g γ a)
      let B:=qJostResponseAt G (qThermalNeutral g γ a) (qLevelTrace 1 g γ a) μ
      ContinuousOn A Jost.retardedDomain ∧ ContinuousOn B Jost.retardedDomain ∧
      (∀ z : ℂ,0<z.re → AnalyticAt ℂ A z ∧ AnalyticAt ℂ B z) ∧
      ∀ z : ℂ,0≤z.re →
        QBFScalarTraceAt μ (qJostX (Jost.outgoingField G 1 z)) (qJostTraceX (A z) (B z)) ∧
        QBFScalarTraceAt μ (qJostY (Jost.outgoingField G 1 z)) (qJostTraceY (A z) (B z)) := by
  filter_upwards [actual_thermal_jacobi_reference zero_lt_one y g] with a T
  intro k U0 τ G μ m
  obtain ⟨A,B⟩:=qJost_boundary_values G T μ
  exact ⟨A,B,fun z p=>qJost_physical_BF_analytic G T μ p,fun z p=>qJost_physical_BF_trace G T m p⟩

#print axioms actual_ordered_BF_from_optics
end AdS4CFT3.Scalar.Thermal
