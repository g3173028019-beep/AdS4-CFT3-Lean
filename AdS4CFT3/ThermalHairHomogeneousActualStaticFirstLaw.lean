import AdS4CFT3.ThermalHairHomogeneousActualStaticRenEnergy
import AdS4CFT3.ThermalHairHomogeneousStaticThermalCharge

/-!
# Physical renormalized thermal first law from the genuine cutoff limit

The scalar counterterm conventions and actual original
radial charge fix the renormalized differential, rather
than thermodynamic integration of a guessed first law.
For real perturbation data the physical normalization
Vol(Σ)/(4πG) times γ times the normalized energy yields
T δS plus BF boundary source work
    γ Vol(Σ)/(4πG) j_bg δα,
where j_bg=κ α_bg−β_bg. Here δR is the true moving
simple-horizon variation of the metric. This proves
the cutoff-limit interpretation of the first law; a
nonlinear family needs its own differentiability to
exchange renormalization and differentiation.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open Polar.Flux Polar.Flux.DynamicChart Polar.Flux.DynamicChart.UVScale
open scoped Topology

def actualStaticPhysicalCutoffVariation (P:PhysicalWeylProblem)
    (vol G κ:ℝ) (α A:ℂ) (φ f v:ℝ→ℂ) (r:ℝ):ℝ:=
  (P.g*staticThermalEnergyScale vol G)*(actualStaticMixedCutoffVariation P κ α A φ f v r).re

theorem actual_static_physical_mixed_first_law
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {φ f v:ℝ→ℂ} {α β A D:ℝ} {J:ℂ} {κ vol G k δR:ℝ} (gn:G≠0)
    (Bg:HomogeneousBFTrace P.mu P.s (masterField φ) (masterOpticalNormal (realLift P.s) φ (realLift P.p)) α β)
    (Var:HomogeneousBFTrace P.mu P.s (masterField v) (masterOpticalNormal (realLift P.s) v (deriv v)) A D)
    (charge:∀r>P.R,staticArealCharge P.g (realLift P.d) (realLift P.s) (realLift P.p) f v r=J)
    (moving:J=((k*P.R*δR/2:ℝ):ℂ)):
    Tendsto (actualStaticPhysicalCutoffVariation P vol G κ α A φ f v) atTop
      (𝓝 (staticHawkingTemperature k*staticHorizonEntropyDerivative vol G P.R δR+
        (P.g*staticThermalEnergyScale vol G)*(κ*α-β)*A)):=by
  have H:=actual_static_mixed_energy_variation_limit B Bg Var charge κ
  have L:=(Complex.continuous_re.continuousAt.tendsto.comp H).const_mul (P.g*staticThermalEnergyScale vol G)
  have energy:=actual_static_charge_thermal_first_law (vol:=vol) (G:=G) gn moving
  have E:(P.g*staticThermalEnergyScale vol G)*(J/(P.g:ℂ)+((κ:ℂ)*(α:ℂ)-(β:ℂ))*(A:ℂ)).re=
      staticHawkingTemperature k*staticHorizonEntropyDerivative vol G P.R δR+
        (P.g*staticThermalEnergyScale vol G)*(κ*α-β)*A:=by
    rw [moving,←Complex.ofReal_div,←Complex.ofReal_mul,←Complex.ofReal_sub,←Complex.ofReal_mul,←Complex.ofReal_add,
      Complex.ofReal_re]
    rw [moving,Complex.ofReal_re] at energy
    rw [←energy]
    field_simp [B.gpos.ne'] <;> ring
  rw [E] at L
  exact L

theorem actual_static_mixed_fixed_source_first_law
    {P:PhysicalWeylProblem} (B:WeylBackground P)
    {φ f v:ℝ→ℂ} {α β A D:ℝ} {J:ℂ} {κ vol G k δR:ℝ} (gn:G≠0)
    (Bg:HomogeneousBFTrace P.mu P.s (masterField φ) (masterOpticalNormal (realLift P.s) φ (realLift P.p)) α β)
    (Var:HomogeneousBFTrace P.mu P.s (masterField v) (masterOpticalNormal (realLift P.s) v (deriv v)) A D)
    (charge:∀r>P.R,staticArealCharge P.g (realLift P.d) (realLift P.s) (realLift P.p) f v r=J)
    (moving:J=((k*P.R*δR/2:ℝ):ℂ)) (source0:κ*α-β=0):
    Tendsto (actualStaticPhysicalCutoffVariation P vol G κ α A φ f v) atTop
      (𝓝 (staticHawkingTemperature k*staticHorizonEntropyDerivative vol G P.R δR)):=by
  simpa only [source0,mul_zero,zero_mul,add_zero] using
    actual_static_physical_mixed_first_law (κ:=κ) B gn Bg Var charge moving

#print axioms actual_static_physical_mixed_first_law
#print axioms actual_static_mixed_fixed_source_first_law
end AdS4CFT3.Scalar.Thermal.Homogeneous
