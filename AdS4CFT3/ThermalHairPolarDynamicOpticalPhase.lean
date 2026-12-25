import AdS4CFT3.ThermalHairPolarDynamicIngoingEnergy
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Actual ingoing optical phase for a growing mode

For the established infalling factor exp(z τ(r)) with τ→−∞ at a
nonextremal future horizon, Re(z)>0 suffices for the zero phase
limit. Rapid oscillation in Im(z) does not affect this conclusion.
The actual chart energy endpoint therefore needs no stronger phase
decay estimate or a bound on its derivative.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Complex Filter Set
open scoped Topology

theorem actual_optical_factor_zero {R:ℝ} {τ:ℝ→ℝ} (H:Tendsto τ (𝓝[>]R) atBot)
    {z:ℂ} (zp:0<z.re):
    Tendsto (fun r=>Complex.exp (z*(τ r:ℂ))) (𝓝[>]R) (𝓝 0):=by
  have j:Tendsto (fun r=>z.re*τ r) (𝓝[>]R) atBot:=
    (tendsto_const_mul_atBot_of_pos zp).2 H
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (Real.tendsto_exp_atBot.comp j).congr'
  filter_upwards with r
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rfl

theorem actual_ingoing_optical_phase_zero {R:ℝ} {d s Z p b:ℝ→ℂ} {D k p₀ B γ lam z:ℂ}
    (dz:Tendsto d (𝓝[>]R) (𝓝 D)) (sz:Tendsto s (𝓝[>]R) (𝓝 0))
    (Zz:Tendsto Z (𝓝[>]R) (𝓝 k)) (pz:Tendsto p (𝓝[>]R) (𝓝 p₀))
    (bz:Tendsto b (𝓝[>]R) (𝓝 B)) (tn:total R D 0 k p₀ γ lam≠0)
    (sn:∀ᶠ r in 𝓝[>]R,s r≠0) (zp:0<z.re)
    {τ:ℝ→ℝ} (H:Tendsto τ (𝓝[>]R) atBot)
    {a:ℝ→Advanced} {A:Advanced} (J:IngoingDataLimits R a A) {w:ℝ→Cell}
    (W:∀ᶠ r in 𝓝[>]R,w r=stationary r (s r) z (Complex.exp (z*(τ r:ℂ))) (a r)):
    ∀i,Tendsto (fun r=>phaseCurve d s Z p b γ lam z w r i) (𝓝[>]R) (𝓝 0):=by
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact (lt_irrefl 0 zp)
  exact actual_ingoing_phase_zero dz sz Zz pz bz tn sn zn (actual_optical_factor_zero H zp) J W

#print axioms actual_optical_factor_zero
#print axioms actual_ingoing_optical_phase_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
