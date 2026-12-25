import AdS4CFT3.ThermalHairHomogeneousStaticCutoffDrift
import AdS4CFT3.ThermalHairHomogeneousActualStaticForcedBFLimits

/-!
# True forced static renormalized energy differential

The exact original conserved static charge, the actual
BF endpoint traces, and the true transverse geometry are
compared at the physical radial cutoff. The finite limit
is
    δE_ren = J/γ − β_bg α_var.
Adding the fixed-real-Robin finite counterterm gives
    δE_mixed = J/γ + (κ α_bg−β_bg) α_var.
The source work term is derived from the actual cutoff
variation and not defined by a thermodynamic integral.
This is a linearized radial-cutoff limit; identifying it
with differentiation of any nonlinear renormalized family
would additionally require the family's actual regularity.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

theorem actual_static_renormalized_energy_variation_limit
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {φ f v:ℝ→ℂ} {α β A D J:ℂ}
    (Bg:HomogeneousBFTrace P.mu P.s (masterField φ) (masterOpticalNormal (realLift P.s) φ (realLift P.p)) α β)
    (Var:HomogeneousBFTrace P.mu P.s (masterField v) (masterOpticalNormal (realLift P.s) v (deriv v)) A D)
    (charge:∀r>P.R,staticArealCharge P.g (realLift P.d) (realLift P.s) (realLift P.p) f v r=J):
    Tendsto (actualStaticCutoffEnergyVariation P φ f v) atTop (𝓝 (J/(P.g:ℂ)-β*A)):=by
  have d:Tendsto P.d atTop (𝓝 1):=by
    simpa [physicalCoordinates,toCoordinates,physicalPath,physicalData,uvOrigin] using
      (tendsto_pi_nhds.mp B.exterior.uv) 0
  have D1:Tendsto (realLift P.d) atTop (𝓝 1):=by
    change Tendsto (fun r:ℝ=>(P.d r:ℂ)) _ _
    simpa only [Function.comp_def,Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp d
  have Jterm:Tendsto (fun r=>J/((P.g:ℂ)*realLift P.d r)) atTop (𝓝 (J/(P.g:ℂ))):=by
    have c:Tendsto (fun _:ℝ=>J) atTop (𝓝 J):=tendsto_const_nhds
    have E:=c.div (D1.const_mul (P.g:ℂ)) (mul_ne_zero (Complex.ofReal_ne_zero.mpr B.gpos.ne') one_ne_zero)
    simp only [mul_one] at E
    apply E.congr'
    filter_upwards with r
    rfl
  have drift:=actual_static_BF_curvature_drift_zero B Bg Var
  have pair:Tendsto (fun r=>staticBFScaledScalar v r*
      (homogeneousBFNormal P.s (masterField φ) (masterOpticalNormal (realLift P.s) φ (realLift P.p)) r-
      staticBFScaledScalar φ r/dynBFLog P.mu r)) atTop (𝓝 (-β*A)):=by
    apply (static_BF_counterterm_pair_limit B.mupos Bg Var).congr'
    filter_upwards with r
    rw [static_BF_scaled_value_eq,static_BF_scaled_value_eq]
  have L:= (Jterm.add drift).add pair
  have eq:J/(P.g:ℂ)+0+(-β*A)=J/(P.g:ℂ)-β*A:=by ring
  rw [eq] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop P.R] with r hr
  exact (actual_static_cutoff_energy_charge_decomposition B hr (charge r hr)).symm

def actualStaticMixedCutoffVariation
    (P:PhysicalWeylProblem) (κ:ℝ) (α A:ℂ) (φ f v:ℝ→ℂ) (r:ℝ):ℂ:=
  actualStaticCutoffEnergyVariation P φ f v r+(κ:ℂ)*α*A

theorem actual_static_mixed_energy_variation_limit
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {φ f v:ℝ→ℂ} {α β A D J:ℂ}
    (Bg:HomogeneousBFTrace P.mu P.s (masterField φ) (masterOpticalNormal (realLift P.s) φ (realLift P.p)) α β)
    (Var:HomogeneousBFTrace P.mu P.s (masterField v) (masterOpticalNormal (realLift P.s) v (deriv v)) A D)
    (charge:∀r>P.R,staticArealCharge P.g (realLift P.d) (realLift P.s) (realLift P.p) f v r=J) (κ:ℝ):
    Tendsto (actualStaticMixedCutoffVariation P κ α A φ f v) atTop (𝓝 (J/(P.g:ℂ)+((κ:ℂ)*α-β)*A)):=by
  have H:=(actual_static_renormalized_energy_variation_limit B Bg Var charge).add_const ((κ:ℂ)*α*A)
  have e:J/(P.g:ℂ)-β*A+(κ:ℂ)*α*A=J/(P.g:ℂ)+((κ:ℂ)*α-β)*A:=by ring
  rwa [e] at H

#print axioms actual_static_renormalized_energy_variation_limit
end AdS4CFT3.Scalar.Thermal.Homogeneous
