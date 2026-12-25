import AdS4CFT3.ThermalHairHomogeneousLegacyPhysicalJacobiProblem

/-! Actual regular scalar from the original real loaded Jacobi equation.
The original real horizon derivative and continuous seed transfer to the
true complex scalar master, and actual completeness gives the global
forced Volterra class. -/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem realLift_regular_scalar_derivative_tip {R:ℝ} {w:ℝ→ℝ} {uH:ℝ}
    (V:∀r>R,DifferentiableAt ℝ w r) (Wtip:Tendsto (deriv w) (𝓝[>]R) (𝓝 uH)):
    Tendsto (deriv (realLift w)) (𝓝[>]R) (𝓝 (uH:ℂ)):=by
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp Wtip).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (V r hr).hasDerivAt.ofReal_comp.deriv.symm

theorem LegacyPhysicalJacobiMatch.actual_legacy_regular_scalar
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {D F φ v1 v2 w:ℝ→ℝ} {a J uH:ℝ}
    (M:LegacyPhysicalJacobiMatch P D F φ v1 v2)
    (G:QBFJacobiBackground P.R P.g D F φ v1)
    (H:QBFLoadedMode P.R D F (qBFJacobiLoad P.g J D F φ v2 w) w)
    (W:Continuous w) (h0:w P.R=a) (Wtip:Tendsto (deriv w) (𝓝[>]P.R) (𝓝 uH)):
    ActualStaticForcedSolution P a J (realLift w):=by
  have F:=M.actual_master_from_legacy G H
  have D:∀r>P.R,DifferentiableAt ℝ (realLift w) r:=
    fun r hr=>(H.scalar r hr).hasDerivAt.ofReal_comp.differentiableAt
  have c:Continuous (realLift w):=Complex.continuous_ofReal.comp W
  have a0:realLift w P.R=(a:ℂ):=congrArg (fun x:ℝ=>(x:ℂ)) h0
  exact A.actual_static_regular_forced_field_complete B T (a:=(a:ℂ)) (J:=(J:ℂ))
    (v:=realLift w) c a0 D F (realLift_regular_scalar_derivative_tip H.scalar Wtip)

#print axioms LegacyPhysicalJacobiMatch.actual_legacy_regular_scalar
end AdS4CFT3.Scalar.Thermal.Homogeneous
