import AdS4CFT3.ThermalHairHomogeneousActualStaticForcedSolution
import AdS4CFT3.ThermalHairHomogeneousStaticForcedCompleteness

/-!
# Completeness of the actual independent thermal-charge scalar solution space

Any genuine regular static scalar Jacobi solution with the
same conserved J and scalar seed a, whose first radial
derivative has a finite tip limit, is in the unique actual
forced Volterra exterior solution class. The vanishing
principal coefficient makes its horizon momentum zero.
Thus the actual family captures all such genuine static
solutions; it is not simply one selected branch among
uncontrolled static fields. Its derivative trace follows
from the true indicial equation, including the J source.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open Polar.Frequency
open scoped Topology

theorem actual_static_forced_differential_readout
    {P:PhysicalWeylProblem} (B:WeylBackground P) {J:ℂ} {v:ℝ→ℂ}
    (V:∀r>P.R,DifferentiableAt ℝ v r)
    (H:staticArealForcedMaster P.R P.g J (realLift P.d) (realLift P.s)
      (realLift P.p) (realLift P.M) v (deriv v)):
    ForcedStaticDifferential P.R (fun r=>(actualHomogeneousRadialLoad P r:ℂ))
      (actualStaticThermalLoad P J) (Jost.principal P.s) v:=by
  have M:scalarMomentum (realLift P.s) (deriv v)=Jost.momentum (Jost.principal P.s) v:=by
    funext r
    unfold scalarMomentum Jost.momentum Jost.principal realLift
    push_cast
    rfl
  refine ⟨V,?_⟩
  intro r hr
  have q:=H r hr
  rw [M,actual_homogeneous_master_Jost_load B hr (0:ℂ) v,
    actual_static_thermal_source_readout B J hr] at q
  simpa only [zero_pow (by norm_num:2≠0),zero_mul,add_zero] using q

theorem ActualHomogeneousJostData.actual_static_regular_forced_field_complete
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    (B:WeylBackground P) {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J uH:ℂ} {v:ℝ→ℂ} (Cont:Continuous v) (ha:v P.R=a)
    (V:∀r>P.R,DifferentiableAt ℝ v r)
    (H:staticArealForcedMaster P.R P.g J (realLift P.d) (realLift P.s)
      (realLift P.p) (realLift P.M) v (deriv v))
    (tip:Tendsto (deriv v) (𝓝[>]P.R) (𝓝 uH)):
    ActualStaticForcedSolution P a J v:=by
  have I:Tendsto (fun r:ℝ=>r) (𝓝[>]P.R) (𝓝 P.R):=nhdsWithin_le_nhds
  have S:Tendsto P.s (𝓝[>]P.R) (𝓝 0):=by
    apply (show Tendsto (fun r:ℝ=>P.s r/(r-P.R)*(r-P.R)) (𝓝[>]P.R) (𝓝 0)
      by simpa only [sub_self,mul_zero] using T.speedRatio.mul (I.sub_const P.R)).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    field_simp [(sub_pos.mpr (show P.R<r from hr)).ne']
  have pr:Tendsto (Jost.principal P.s) (𝓝[>]P.R) (𝓝 0):=by
    change Tendsto (fun r=>r^2*P.s r) (𝓝[>]P.R) (𝓝 0)
    simpa only [mul_zero] using (I.pow 2).mul S
  have M0:Tendsto (Jost.momentum (Jost.principal P.s) v) (𝓝[>]P.R) (𝓝 0):=by
    change Tendsto (fun r=>(Jost.principal P.s r:ℂ)*deriv v r) (𝓝[>]P.R) (𝓝 0)
    simpa only [Function.comp_def,Complex.ofReal_zero,zero_mul] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp pr).mul tip
  exact ⟨forced_static_complete_volterra (actual_static_thermal_homogeneous_admissible A)
    (actual_static_thermal_forcing_admissible A T J) (actual_static_forced_differential_readout B V H)
    Cont ha M0,V,H⟩

theorem ActualHomogeneousJostData.actual_static_forced_regular_derivative_trace
    {P:PhysicalWeylProblem} {τ:ℝ→ℝ} (A:ActualHomogeneousJostData P τ)
    {d₀ p₀ p₁ l B₀ U₀:ℝ}
    (T:HorizonLimits P.R A.k d₀ p₀ p₁ l B₀ U₀ P.d P.s P.p P.b P.M)
    {a J:ℂ} {v:ℝ→ℂ} (H:ActualStaticForcedSolution P a J v):
    Tendsto (deriv v) (𝓝[>]P.R)
      (𝓝 (((A.u0:ℂ)*a+2*J*((p₀+P.R*p₁:ℝ):ℂ))/((P.R^2*A.k:ℝ):ℂ))):=
  forcedStaticVolterra_regular_derivative (actual_static_thermal_homogeneous_admissible A)
    (actual_static_thermal_forcing_admissible A T J) H.volterra
    (Complex.continuous_ofReal.continuousAt.tendsto.comp A.background.tip)
    (actual_static_thermal_source_tip T J) A.background.principal_normal
    (mul_pos (sq_pos_of_pos T.radius) T.gravity)

#print axioms ActualHomogeneousJostData.actual_static_regular_forced_field_complete
end AdS4CFT3.Scalar.Thermal.Homogeneous
