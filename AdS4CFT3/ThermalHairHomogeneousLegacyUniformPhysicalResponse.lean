import AdS4CFT3.ThermalHairHomogeneousLegacyUniformKGTangent
import AdS4CFT3.ThermalHairHomogeneousLegacyPhysicalMetricPacket
import AdS4CFT3.ThermalHairHomogeneousActualStaticThermalMatrix

/-! # Actual physical canonical response of a first-order uniform nonlinear family

The original nonlinear real family with only local uniform
radial-profile differentiability gives the same physical
conserved charge and actual global forced scalar solution.
The canonical static metric/BF/temperature response follows
from the existing physical radial problem and its regular
solution completeness. In particular one no longer needs
joint C² of the parameter-spatial family to obtain the full
fixed-radius tangent, provided the true local radial profile
first jets and regular scalar/lapse endpoints hold.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_legacy_uniform_nonlinear_family_response
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ) (B:WeylBackground P)
    (M:StaticMetricBasis P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {t a uH:ℝ} {V v1 v2:ℝ→ℝ} {m χ φ p:QBFArealChart→ℝ}
    (Q:LegacyUniformArealEquilibria P.R P.g t V v1 v2 m χ φ p)
    (matchP:LegacyPhysicalJacobiMatch P (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (fun r=>v1 (φ (t,r))) (fun r=>v2 (φ (t,r))))
    (W:Continuous (legacyUniformVariation φ t)) (a0:legacyUniformVariation φ t P.R=a)
    (tip:Tendsto (deriv (legacyUniformVariation φ t)) (𝓝[>]P.R) (𝓝 uH))
    (Z:Continuous (legacyUniformVariation χ t)) (Z0:Tendsto (legacyUniformVariation χ t) atTop (𝓝 0)):
    ∃J:ℝ,
      (∀r>P.R,qBFJacobiCurrent P.g (qBFMetricLapse χ t) (qBFMetricBlack m t)
        (qBFFamilySlice φ t) (legacyUniformVariation m t) (legacyUniformVariation φ t) r=J)∧
      ActualStaticMetricSolution P a J (M.boundary.alpha a J) (M.boundary.beta a J) uH
        (realLift (legacyUniformVariation φ t)) (fun r:ℝ=> -(legacyUniformVariation χ t r:ℂ))∧
      EqOn (fun r:ℝ=> -2*(legacyUniformVariation m t r:ℂ)/(r:ℂ))
        (actualStaticBlackeningVariation P J (realLift (legacyUniformVariation φ t))) (Ioi P.R)∧
      Tendsto (fun r=>(actualStaticGravityVariation P J (realLift (legacyUniformVariation φ t))
        (fun r:ℝ=> -(legacyUniformVariation χ t r:ℂ)) r+
          ((deriv (actualGravityProfile P) r:ℝ):ℂ)*(2*(J:ℂ)/((A.k:ℂ)*(P.R:ℂ))))/(4*(Real.pi:ℂ)))
        (𝓝[>]P.R) (𝓝 (M.temperature A.k d₀ l p₀ a J)):=by
  obtain ⟨J,C,_,_⟩:=Q.actual_uniform_nonlinear_Jacobi_reduction
  let L:LegacyRegularMetricTangent P (qBFMetricLapse χ t) (qBFMetricBlack m t)
      (qBFFamilySlice φ t) (fun r=>v1 (φ (t,r))) (fun r=>v2 (φ (t,r))) a J uH:=
    ⟨legacyUniformVariation m t,legacyUniformVariation χ t,legacyUniformVariation φ t,
      matchP,Q.background,Q.tangent,C,W,a0,tip,Z,Z0⟩
  obtain ⟨α,β,F,E⟩:=L.actual_metric_packet A B T
  obtain ⟨e,f⟩:=M.boundary.actual_BF_unique A B T F.scalar F.BF
  have K:=M.actual_temperature_trace A B T F
  rw [e,f] at F
  exact ⟨J,C,F,E,K⟩

#print axioms actual_legacy_uniform_nonlinear_family_response
end AdS4CFT3.Scalar.Thermal.Homogeneous
