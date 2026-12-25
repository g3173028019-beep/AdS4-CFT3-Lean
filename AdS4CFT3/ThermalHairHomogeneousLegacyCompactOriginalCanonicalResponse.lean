import AdS4CFT3.ThermalHairHomogeneousLegacyCompactOnShellAreal
import AdS4CFT3.ThermalHairHomogeneousLegacyUniformPhysicalResponse
import AdS4CFT3.ThermalHairHomogeneousLegacyQuarticCanonicalResponse

/-! # Actual canonical physical response of the moving compact quartic on-shell branch

Every family field is the literal pullback of its original
compact profile, and every compact equation is the original
Einstein–KG equation in u=(R/r)² coordinates. With local
uniform first-order parameter profile data, the actual weak
areal family satisfies the exact original Jacobi equations.
For the genuine base radial saddle and its physical regular
horizon/UV data, the same actual ordinary derivative has the
full canonical global scalar, lapse, mass, BF and temperature
readouts. No further joint C² parameter hypothesis is needed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_compact_original_canonical_response
    {γ lam μ t h:ℝ} {R:ℝ→ℝ} {m χ φ P dm dχ dφ dP:ℝ→ℝ→ℝ}
    (Q:LegacyCompactOnShellFamily γ t (qBFPotential h) (qBFQuarticForce h) (qBFQuarticCurvature h)
      R m χ φ P dm dχ dφ dP)
    {δR:ℝ} (D:HasDerivAt R δR t) (Rp:0<R t)
    {I:LegacyQuarticPhysicalInputs (R t) γ lam μ t h
      (legacyCompactChart R m) (legacyCompactChart R χ) (legacyCompactChart R φ)}
    (C:LegacyQuarticCanonicalResponse I)
    {a uH:ℝ}
    (W:Continuous (legacyUniformVariation (legacyCompactChart R φ) t))
    (a0:legacyUniformVariation (legacyCompactChart R φ) t (R t)=a)
    (tip:Tendsto (deriv (legacyUniformVariation (legacyCompactChart R φ) t)) (𝓝[>]R t) (𝓝 uH))
    (Z:Continuous (legacyUniformVariation (legacyCompactChart R χ) t))
    (Z0:Tendsto (legacyUniformVariation (legacyCompactChart R χ) t) atTop (𝓝 0)):
    let mc:=legacyCompactChart R m
    let χc:=legacyCompactChart R χ
    let φc:=legacyCompactChart R φ
    let S:=legacyQuarticProblem (R t) γ lam μ t h mc χc φc
    ∃J:ℝ,
      (∀r>R t,qBFJacobiCurrent γ (qBFMetricLapse χc t) (qBFMetricBlack mc t)
        (qBFFamilySlice φc t) (legacyUniformVariation mc t) (legacyUniformVariation φc t) r=J)∧
      ActualStaticMetricSolution S a J (C.staticMetric.boundary.alpha a J)
        (C.staticMetric.boundary.beta a J) uH (realLift (legacyUniformVariation φc t))
        (fun r:ℝ=> -(legacyUniformVariation χc t r:ℂ))∧
      EqOn (fun r:ℝ=> -2*(legacyUniformVariation mc t r:ℂ)/(r:ℂ))
        (actualStaticBlackeningVariation S J (realLift (legacyUniformVariation φc t))) (Ioi (R t))∧
      Tendsto (fun r=>(actualStaticGravityVariation S J (realLift (legacyUniformVariation φc t))
        (fun r:ℝ=> -(legacyUniformVariation χc t r:ℂ)) r+
          ((deriv (actualGravityProfile S) r:ℝ):ℂ)*(2*(J:ℂ)/((C.J.k:ℂ)*(R t:ℂ))))/(4*(Real.pi:ℂ)))
        (𝓝[>]R t) (𝓝 (C.staticMetric.temperature C.J.k I.H.dH (γ*R t*I.H.pH^2) I.H.pH a J)):=by
  dsimp only
  exact actual_legacy_uniform_nonlinear_family_response C.J C.background C.staticMetric C.horizon
    (Q.actual_weak_areal_equilibria D Rp)
    (legacyActualWeylProblem_match (R t) γ lam μ t (qBFPotential h) (qBFQuarticForce h)
      (qBFQuarticCurvature h) (legacyCompactChart R m) (legacyCompactChart R χ) (legacyCompactChart R φ)) W a0 tip Z Z0

#print axioms actual_compact_original_canonical_response
end AdS4CFT3.Scalar.Thermal.Homogeneous
