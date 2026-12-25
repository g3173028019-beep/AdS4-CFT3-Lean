import AdS4CFT3.ThermalHairHomogeneousLegacyPhysicalRegularScalar
import AdS4CFT3.ThermalHairHomogeneousActualStaticReconstruction

/-!
# Package the original regular mass/lapse/scalar tangent and its actual charge

The original nonlinear real tangent carries exactly
one physical scalar and one thermal integration
charge, together with its original lapse variation.
This packet retains the old original equations,
background identification, regular scalar tip and
normalized lapse. The separate scalar, lapse and
blackening readouts all refer to this same original
tangent, permitting small checked metric assembly
without an oversized theorem elaboration context.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

structure LegacyRegularMetricTangent (P:PhysicalWeylProblem) (D F φ v1 v2:ℝ→ℝ)
    (a J uH:ℝ) where
  m : ℝ→ℝ
  z : ℝ→ℝ
  w : ℝ→ℝ
  matchP : LegacyPhysicalJacobiMatch P D F φ v1 v2
  background : QBFJacobiBackground P.R P.g D F φ v1
  tangent : QBFJacobiTangent P.R P.g D F φ v1 v2 m z w
  charge : ∀r>P.R,qBFJacobiCurrent P.g D F φ m w r=J
  scalarCont : Continuous w
  scalarTip : w P.R=a
  scalarNormal : Tendsto (deriv w) (𝓝[>]P.R) (𝓝 uH)
  lapseCont : Continuous z
  lapseUV : Tendsto z atTop (𝓝 0)

namespace LegacyRegularMetricTangent
variable {P:PhysicalWeylProblem} {D F φ v1 v2:ℝ→ℝ} {a J uH:ℝ}
    (Q:LegacyRegularMetricTangent P D F φ v1 v2 a J uH)
def scalar : ℝ→ℂ:=realLift Q.w
def lapse (r:ℝ):ℂ:= -(Q.z r:ℂ)
def blackening (r:ℝ):ℂ:= -2*(Q.m r:ℂ)/(r:ℂ)

theorem actual_scalar {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M):
    ActualStaticForcedSolution P a J Q.scalar:=
  Q.matchP.actual_legacy_regular_scalar A B T Q.background
    (bf_static_einstein_scalar_reduce Q.background Q.tangent Q.charge)
    Q.scalarCont Q.scalarTip Q.scalarNormal

theorem actual_scalar_tip_derivative:
    Tendsto (deriv Q.scalar) (𝓝[>]P.R) (𝓝 (uH:ℂ)):=
  realLift_regular_scalar_derivative_tip Q.tangent.scalar Q.scalarNormal

theorem actual_lapse_jet:
    ∀r>P.R,HasDerivAt Q.lapse
      (2*(P.g:ℂ)*(r:ℂ)*realLift P.p r*deriv Q.scalar r) r:=
  Q.matchP.actual_lapse_from_legacy Q.tangent

theorem actual_lapse_continuous:Continuous Q.lapse:=(Complex.continuous_ofReal.comp Q.lapseCont).neg
theorem actual_lapse_UV_zero:Tendsto Q.lapse atTop (𝓝 0):=by
  change Tendsto (fun r:ℝ=> -(Q.z r:ℂ)) atTop (𝓝 0)
  simpa only [Function.comp_def,Complex.ofReal_zero,neg_zero] using
    (Complex.continuous_ofReal.continuousAt.tendsto.comp Q.lapseUV).neg

theorem actual_blackening_match (B:WeylBackground P):
    EqOn Q.blackening (staticArealBlackRebuild P.g J (realLift P.d) (realLift P.s) (realLift P.p) Q.scalar) (Ioi P.R):=by
  intro r hr
  exact actual_static_charge_metric_readout (actual_homogeneous_background B) hr
    (Q.matchP.actual_charge_from_legacy B Q.charge r hr)

end LegacyRegularMetricTangent

#print axioms LegacyRegularMetricTangent.actual_scalar
#print axioms LegacyRegularMetricTangent.actual_blackening_match
end AdS4CFT3.Scalar.Thermal.Homogeneous
