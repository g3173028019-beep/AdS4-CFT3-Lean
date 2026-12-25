import AdS4CFT3.ThermalHairHomogeneousActualStaticMetricAssembly
import AdS4CFT3.ThermalHairHomogeneousActualStaticForcedCompleteness

/-!
# Complete actual independent static metric tangent classification

Every true regular original static areal Einstein–KG
tangent, with continuous scalar/lapse at the tip,
finite first scalar derivative and fixed boundary
time, automatically has a conserved thermal charge
J. Its scalar is precisely the complete forced
Volterra class, and its strong BF pair exists. The
actual blackening agrees on the exterior with the
algebraic reconstruction from J. The original
constraints and KG recover the full actual metric
solution packet. Thus arbitrary true nonlinear-family
tangents satisfying these regularity hypotheses can
be compared against the independent static response
matrix, not just the specially constructed solutions.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_static_arbitrary_blackening_eq_rebuilt
    {P:PhysicalWeylProblem} (B:WeylBackground P) {J:ℂ} {f v:ℝ→ℂ}
    (C:∀r>P.R,staticArealCharge P.g (realLift P.d) (realLift P.s) (realLift P.p) f v r=J):
    EqOn f (actualStaticBlackeningVariation P J v) (Ioi P.R):=by
  intro r hr
  have G:=actual_homogeneous_background B
  exact actual_static_charge_metric_readout G hr (C r hr)

theorem ActualHomogeneousJostData.actual_static_tangent_complete
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a uH:ℂ} {f ρ v:ℝ→ℂ} (V:Continuous v) (a0:v P.R=a)
    (Rho:Continuous ρ) (UV:Tendsto ρ atTop (𝓝 0))
    (D:Tendsto (deriv v) (𝓝[>]P.R) (𝓝 uH))
    (C:StaticArealConstraintRows P.R P.g (realLift P.d) (realLift P.s) (realLift P.p)
      (realLift P.b) f ρ v (deriv v))
    (K:ActualLinearKGRow P.R P.g 0 (realLift P.d) (realLift P.s) (realLift P.p)
      (realLift P.b) (realLift P.M) f ρ v (deriv v)):
    ∃J α β:ℂ,ActualStaticMetricSolution P a J α β uH v ρ∧
      EqOn f (actualStaticBlackeningVariation P J v) (Ioi P.R)∧
      ∀r>P.R,staticArealCharge P.g (realLift P.d) (realLift P.s) (realLift P.p) f v r=J:=by
  let G:=actual_homogeneous_background B
  obtain ⟨J,Q⟩:=actual_static_charge_constant G C
  have H:=A.actual_static_regular_forced_field_complete B T V a0
    (fun r hr=>(C.scalar r hr).differentiableAt) ((actual_static_forced_master_equivalence G C Q).mp K) D
  obtain ⟨α,β,F⟩:=H.actual_static_metric_assemble B T D Rho UV C.density
  exact ⟨J,α,β,F,actual_static_arbitrary_blackening_eq_rebuilt B Q,Q⟩

#print axioms ActualHomogeneousJostData.actual_static_tangent_complete
end AdS4CFT3.Scalar.Thermal.Homogeneous
