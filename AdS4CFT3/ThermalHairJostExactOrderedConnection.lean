import AdS4CFT3.ThermalHairJostOrderedBFData
import AdS4CFT3.ThermalHairOrderedJostExistence

/-!
# Unconditional horizon-to-boundary connection for original finite hair

The actual nonextremal surface gravity and the original nonlinear
static Jacobi reference discharge the two geometric inputs of the
scattering construction. The normalized incoming family on the
whole exterior has the displayed analytic and limiting-absorption
strong BF coefficients, before choosing any further Robin drive.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal
open Set Filter
open scoped Topology

theorem actual_ordered_strong_BF_family {μ γ : ℝ} (m : 0<μ) (y : γ≠0) (g : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,∃ h : ℂ→ℝ→ℂ,∃ A B : ℂ→ℂ,
      ContinuousOn A Jost.retardedDomain ∧ ContinuousOn B Jost.retardedDomain ∧
      (∀ z : ℂ,0<z.re → AnalyticAt ℂ A z ∧ AnalyticAt ℂ B z) ∧
      ∀ z : ℂ,0≤z.re →
        qOrderedIngoingSeed g γ a z 1 (h z) ∧ qOrderedSeedDifferential g γ a z 1 (h z) ∧
        let ψ:=Jost.staticField z (qArealTortoise (qTR g γ a) (qThermalHessianD g γ a) (qThermalHessianF g γ a)) (h z)
        QBFScalarTraceAt μ (qJostX ψ) (qJostTraceX (A z) (B z)) ∧
        QBFScalarTraceAt μ (qJostY ψ) (qJostTraceY (A z) (B z)) := by
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (actual_ordered_surface_gravity g γ),
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_positive_temperature g γ),
    actual_thermal_jacobi_reference zero_lt_one y g,actual_ordered_BF_from_optics y g] with a N temp T data
  have G:=qJost_background N (by positivity) T.potentialCont
  obtain ⟨c,d,analytic,trace⟩:=data G μ m
  refine ⟨Jost.selected G 1,_,_,c,d,analytic,?_⟩
  intro z p
  obtain ⟨E,M⟩:=Jost.selected_spec G 1 p
  exact ⟨E,⟨M,E.horizon,E.regular_derivative G p⟩,trace z p⟩

#print axioms actual_ordered_strong_BF_family
end AdS4CFT3.Scalar.Thermal
