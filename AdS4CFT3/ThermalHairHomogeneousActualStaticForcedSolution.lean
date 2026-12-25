import AdS4CFT3.ThermalHairHomogeneousStaticTrueForcing
import AdS4CFT3.ThermalHairHomogeneousStaticForcedHorizonSlope

/-!
# Actual independent static thermal-charge solution on the whole exterior

For each actual background and arbitrary complex static scalar
seed a and conserved thermal charge J, construct one genuinely
regular forced solution of the original scalar Jacobi equation.
The true load is U_r plus the original geometric forcing
2J(r p)'. The principal vanishes as R²k(r−R).
The actual first regular derivative is therefore
    v'(R+)=(u₀ a+2J(p₀+R p₁))/(R² k).
No dynamical limit is used to set J=0; its independent physical
source is retained throughout the actual exterior solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology Interval

theorem actual_static_forced_master_readout
    {P:PhysicalWeylProblem} (B:WeylBackground P) (J:ℂ) {v:ℝ→ℂ}
    (F:ForcedStaticDifferential P.R (fun r=>(actualHomogeneousRadialLoad P r:ℂ))
      (actualStaticThermalLoad P J) (Jost.principal P.s) v):
    staticArealForcedMaster P.R P.g J (realLift P.d) (realLift P.s)
      (realLift P.p) (realLift P.M) v (deriv v):=by
  have momentum:scalarMomentum (realLift P.s) (deriv v)=Jost.momentum (Jost.principal P.s) v:=by
    funext r
    unfold scalarMomentum Jost.momentum Jost.principal realLift
    push_cast
    rfl
  intro r hr
  rw [momentum,actual_homogeneous_master_Jost_load B hr (0:ℂ) v,
    actual_static_thermal_source_readout B J hr]
  simpa only [zero_pow (by norm_num:2≠0),zero_mul,add_zero] using F.momentum r hr

structure ActualStaticForcedSolution (P:PhysicalWeylProblem) (a J:ℂ) (v:ℝ→ℂ):Prop where
  volterra : ForcedStaticVolterraSeed P.R (fun r=>(actualHomogeneousRadialLoad P r:ℂ))
    (actualStaticThermalLoad P J) (Jost.principal P.s) a v
  field : ∀r>P.R,DifferentiableAt ℝ v r
  master : staticArealForcedMaster P.R P.g J (realLift P.d) (realLift P.s)
    (realLift P.p) (realLift P.M) v (deriv v)

theorem ActualHomogeneousJostData.actual_static_forced_global_solution
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M) (a J:ℂ):
    ∃v,ActualStaticForcedSolution P a J v∧
      Tendsto (deriv v) (𝓝[>]P.R)
        (𝓝 (((A.u0:ℂ)*a+2*J*((p₀+P.R*p₁:ℝ):ℂ))/((P.R^2*A.k:ℝ):ℂ))):=by
  let Q:=actual_static_thermal_forcing_admissible A T J
  let U:=actual_static_thermal_homogeneous_admissible A
  obtain ⟨v,H⟩:=forcedStaticVolterra_seed_exist U Q a
  have F:=forcedStaticVolterra_differential U Q H
  have tip:Tendsto (fun r:ℝ=>(actualHomogeneousRadialLoad P r:ℂ)) (𝓝[>]P.R)
      (𝓝 (A.u0:ℂ)):=Complex.continuous_ofReal.continuousAt.tendsto.comp A.background.tip
  have slope:=forcedStaticVolterra_regular_derivative U Q H tip (actual_static_thermal_source_tip T J)
    A.background.principal_normal (mul_pos (sq_pos_of_pos T.radius) T.gravity)
  exact ⟨v,⟨H,F.field,actual_static_forced_master_readout B J F⟩,slope⟩

theorem ActualHomogeneousJostData.actual_static_forced_global_unique
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J:ℂ} {v w:ℝ→ℂ}
    (V:ActualStaticForcedSolution P a J v) (W:ActualStaticForcedSolution P a J w):
    EqOn v w (Ici P.R):=
  forcedStaticVolterra_seed_unique (actual_static_thermal_homogeneous_admissible A)
    (actual_static_thermal_forcing_admissible A T J) V.volterra W.volterra

#print axioms ActualHomogeneousJostData.actual_static_forced_global_solution
#print axioms ActualHomogeneousJostData.actual_static_forced_global_unique
end AdS4CFT3.Scalar.Thermal.Homogeneous
