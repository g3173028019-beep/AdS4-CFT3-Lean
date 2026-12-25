import AdS4CFT3.ThermalHairHomogeneousActualStaticLapse
import AdS4CFT3.ThermalHairHomogeneousStaticThermalCharge
import AdS4CFT3.ThermalHairHomogeneousStaticBlackeningTipGeneric

/-!
# Genuine static Einstein–KG perturbation with independent conserved thermal charge

The actual global forced scalar has strong BF endpoints.
The true lapse load admits a unique boundary-time
normalized regular primitive. The original angular
constraint and static scalar equation then reconstruct
the actual blackening perturbation from the independent
J. Its old-coordinate horizon value is −2J/(R D_H),
so J≠0 corresponds to a moving horizon, not the static
continuation at fixed horizon radius. The independently
proved finite derivative of v remains regular.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

def actualStaticBlackeningVariation (P:PhysicalWeylProblem) (J:ℂ) (v:ℝ→ℂ):ℝ→ℂ:=
  staticArealBlackRebuild P.g J (realLift P.d) (realLift P.s) (realLift P.p) v

theorem actual_static_blackening_variation_tip
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {k d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {v:ℝ→ℂ} {a J:ℂ} (H:ActualStaticForcedSolution P a J v):
    Tendsto (actualStaticBlackeningVariation P J v) (𝓝[>]P.R) (𝓝 (-2*J/((P.R:ℂ)*(d₀:ℂ)))):=by
  have D:Tendsto (realLift P.d) (𝓝[>]P.R) (𝓝 (d₀:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp T.lapseTip
  have p:Tendsto (realLift P.p) (𝓝[>]P.R) (𝓝 (p₀:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp T.scalarTip
  have v0:Tendsto v (𝓝[>]P.R) (𝓝 a):=H.volterra.horizon ▸ H.volterra.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨sl,_⟩:=StaticFrequency.actual_horizon_real_speed_redshift_limits T B.geom
  have S:Tendsto (realLift P.s) (𝓝[>]P.R) (𝓝 0):=by
    change Tendsto (fun r:ℝ=>(P.s r:ℂ)) _ _
    simpa only [Function.comp_def,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp sl
  exact static_charge_blackening_tip_limit (Complex.ofReal_ne_zero.mpr T.radius.ne')
    (Complex.ofReal_ne_zero.mpr T.lapseTipPos.ne') D S p v0

structure ActualStaticMetricSolution (P:PhysicalWeylProblem) (a J α β uH:ℂ) (v ρ:ℝ→ℂ):Prop where
  scalar : ActualStaticForcedSolution P a J v
  BF : HomogeneousBFTrace P.mu P.s (masterField v) (masterOpticalNormal (realLift P.s) v (deriv v)) α β
  scalarTip : Tendsto (deriv v) (𝓝[>]P.R) (𝓝 uH)
  lapseCont : Continuous ρ
  lapseUV : Tendsto ρ atTop (𝓝 0)
  constraints : StaticArealConstraintRows P.R P.g (realLift P.d) (realLift P.s) (realLift P.p)
    (realLift P.b) (actualStaticBlackeningVariation P J v) ρ v (deriv v)
  KG : ActualLinearKGRow P.R P.g 0 (realLift P.d) (realLift P.s) (realLift P.p)
    (realLift P.b) (realLift P.M) (actualStaticBlackeningVariation P J v) ρ v (deriv v)
  charge : ∀r>P.R,staticArealCharge P.g (realLift P.d) (realLift P.s) (realLift P.p)
    (actualStaticBlackeningVariation P J v) v r=J

theorem ActualHomogeneousJostData.actual_static_independent_metric_solution
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M) (a J:ℂ):
    let uH:=((A.u0:ℂ)*a+2*J*((p₀+P.R*p₁:ℝ):ℂ))/((P.R^2*A.k:ℝ):ℂ)
    ∃α β:ℂ,∃v ρ:ℝ→ℂ,ActualStaticMetricSolution P a J α β uH v ρ∧
      Tendsto (actualStaticBlackeningVariation P J v) (𝓝[>]P.R)
        (𝓝 (-2*J/((P.R:ℂ)*(d₀:ℂ))))∧
      Tendsto (deriv ρ) (𝓝[>]P.R) (𝓝 (2*(P.g:ℂ)*(P.R:ℂ)*(p₀:ℂ)*uH)):=by
  obtain ⟨v,H,Vtip⟩:=A.actual_static_forced_global_solution B T a J
  obtain ⟨α,β,F⟩:=H.actual_static_forced_scalar_BF B T
  obtain ⟨ρ,C,L,uv,Ltip⟩:=actual_static_boundary_normalized_regular_lapse B T H F Vtip
  obtain ⟨G,K,charge⟩:=actual_static_forced_master_reconstruct (actual_homogeneous_background B)
    (fun r hr=>(H.field r hr).hasDerivAt) L H.master
  exact ⟨α,β,v,ρ,⟨H,F,Vtip,C,uv,G,K,charge⟩,actual_static_blackening_variation_tip B T H,Ltip⟩

#print axioms ActualHomogeneousJostData.actual_static_independent_metric_solution
end AdS4CFT3.Scalar.Thermal.Homogeneous
