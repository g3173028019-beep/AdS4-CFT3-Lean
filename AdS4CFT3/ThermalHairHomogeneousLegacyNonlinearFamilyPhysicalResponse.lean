import AdS4CFT3.ThermalHairHomogeneousLegacyPhysicalMetricPacket
import AdS4CFT3.ThermalHairHomogeneousActualStaticThermalMatrix

/-!
# Original nonlinear QBFArealEquilibria tangent meets the actual physical static response

Use the original named nonlinear on-shell family
theorem to obtain its genuine real thermal charge,
forced Jacobi master and exact mass reconstruction,
then transport that *same tangent* to the actual
regular P global metric solution. Its BF coefficients
are given by the independently constructed static
matrix, and the moving-horizon temperature response
uses exactly the same charge J. The hypotheses are
explicit matching of the physical backgrounds,
the original actual family and its horizon/lapse
regularity; no nonlinear source map or arbitrary
frequency stability is presumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_legacy_nonlinear_family_response
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    (M:StaticMetricBasis P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {t a uH:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ p:QBFArealChart→ℝ}
    (Q:QBFArealEquilibria P.R P.g t V v1 v2 m χ φ p)
    (matchP:LegacyPhysicalJacobiMatch P (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (fun r=>v1 (φ (t,r))) (fun r=>v2 (φ (t,r))))
    (W:Continuous (qBFParamPartial φ t)) (a0:qBFParamPartial φ t P.R=a)
    (tip:Tendsto (deriv (qBFParamPartial φ t)) (𝓝[>]P.R) (𝓝 uH))
    (Z:Continuous (qBFParamPartial χ t)) (Z0:Tendsto (qBFParamPartial χ t) atTop (𝓝 0)):
    ∃J:ℝ,
      (∀r>P.R,qBFJacobiCurrent P.g (qBFMetricLapse χ t) (qBFMetricBlack m t)
        (qBFFamilySlice φ t) (qBFParamPartial m t) (qBFParamPartial φ t) r=J)∧
      ActualStaticMetricSolution P a J (M.boundary.alpha a J) (M.boundary.beta a J) uH
        (realLift (qBFParamPartial φ t)) (fun r:ℝ=> -(qBFParamPartial χ t r:ℂ))∧
      EqOn (fun r:ℝ=> -2*(qBFParamPartial m t r:ℂ)/(r:ℂ))
        (actualStaticBlackeningVariation P J (realLift (qBFParamPartial φ t))) (Ioi P.R)∧
      Tendsto (fun r=>(actualStaticGravityVariation P J (realLift (qBFParamPartial φ t))
        (fun r:ℝ=> -(qBFParamPartial χ t r:ℂ)) r+
          ((deriv (actualGravityProfile P) r:ℝ):ℂ)*(2*(J:ℂ)/((A.k:ℂ)*(P.R:ℂ))))/(4*(Real.pi:ℂ)))
        (𝓝[>]P.R) (𝓝 (M.temperature A.k d₀ l p₀ a J)):=by
  obtain ⟨J,C,_,_⟩:=on_shell_hair_jacobi_reduction Q
  let L:LegacyRegularMetricTangent P (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (fun r=>v1 (φ (t,r))) (fun r=>v2 (φ (t,r))) a J uH:=
    ⟨qBFParamPartial m t,qBFParamPartial χ t,qBFParamPartial φ t,matchP,Q.background,Q.tangent,C,W,a0,tip,Z,Z0⟩
  obtain ⟨α,β,F,E⟩:=L.actual_metric_packet A B T
  obtain ⟨e,f⟩:=M.boundary.actual_BF_unique A B T F.scalar F.BF
  have K:=M.actual_temperature_trace A B T F
  rw [e,f] at F
  exact ⟨J,C,F,E,K⟩

#print axioms actual_legacy_nonlinear_family_response
end AdS4CFT3.Scalar.Thermal.Homogeneous
