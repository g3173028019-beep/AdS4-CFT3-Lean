import AdS4CFT3.HydroElectricRNDyonicTensorRadialEnergy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!
# A regular UV integrating factor for the exact hot-brane shear equation

In reciprocal radius x=1/r the rescaled blackening factor is the
polynomial 1−Mx³+Q²x⁴/4. A globally continuous extension of its
reciprocal may be used to define a primitive at x=0: it coincides with
the true tortoise on the entire UV tail, not just to some order.
The resulting weight tends to one, and the dressed shear momentum
satisfies J′=2zr e H exactly. It removes the troublesome term O(r⁻²)J.
-/
noncomputable section
open Set Complex Filter MeasureTheory
open scoped Interval Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
open Flow CompactDC.SpinTwo
namespace UV
def lapsePoly (h n b x:ℝ):ℝ:=1-mass h n b*x^3+(n^2+b^2)*x^4/4
def integrand (h n b x:ℝ):ℝ:=(max (1/2) (lapsePoly h n b x))⁻¹
def primitive (h n b x:ℝ):ℝ:=∫s in (0:ℝ)..x,integrand h n b s
def weight (h n b:ℝ) (z:ℂ) (r:ℝ):ℂ:=Complex.exp (2*z*(primitive h n b r⁻¹:ℂ))
def J (h n b:ℝ) (z:ℂ) (H:ℝ→ℂ) (r:ℝ):ℂ:=
  weight h n b z r*(r:ℂ)^2*(black h n b r:ℂ)*deriv H r

lemma lapseUV (h n b:ℝ):Continuous (lapsePoly h n b):=by unfold lapsePoly;fun_prop
lemma integrandC (h n b:ℝ):Continuous (integrand h n b):=by
  apply (continuous_const.max (lapseUV h n b)).inv₀
  intro r;exact (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left _ _)).ne'
lemma primitiveD (h n b x:ℝ):HasDerivAt (primitive h n b) (integrand h n b x) x:=
  intervalIntegral.integral_hasDerivAt_right ((integrandC h n b).intervalIntegrable 0 x)
    (integrandC h n b).aestronglyMeasurable.stronglyMeasurableAtFilter (integrandC h n b).continuousAt

theorem polynomial (h n b:ℝ) {r:ℝ} (hr:r≠0):black h n b r=r^2*lapsePoly h n b r⁻¹:=by
  unfold black lapsePoly;field_simp [hr] <;>ring

lemma eventually_regular (h n b:ℝ):∀ᶠr:ℝ in atTop,
    0<r ∧1/2<lapsePoly h n b r⁻¹ ∧r^2/2<black h n b r:=by
  have g:Tendsto (fun r:ℝ=>lapsePoly h n b r⁻¹) atTop (𝓝 1):=by
    have L:=(lapseUV h n b).continuousAt.tendsto.comp tendsto_inv_atTop_zero
    have b:lapsePoly h n b (0:ℝ)=1:=by norm_num [lapsePoly]
    rw [←b];exact L
  filter_upwards [eventually_gt_atTop (0:ℝ),g.eventually_const_lt (by norm_num : (1/2:ℝ)<1)] with r pos g
  exact ⟨pos,g,by rw [polynomial _ _ _ pos.ne'];nlinarith only [mul_lt_mul_of_pos_left g (sq_pos_of_pos pos)]⟩

lemma weight_one (h n b:ℝ) (z:ℂ):Tendsto (weight h n b z) atTop (𝓝 1):=by
  have h0:primitive h n b 0=0:=by simp [primitive]
  have P:Tendsto (fun r:ℝ=>primitive h n b r⁻¹) atTop (𝓝 0):=by
    rw [←h0];exact (primitiveD h n b 0).continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have l:=((Complex.continuous_ofReal.continuousAt.tendsto.comp P).const_mul (2*z)).cexp
  change Tendsto (fun r:ℝ=>Complex.exp (2*z*(primitive h n b r⁻¹:ℂ))) atTop (𝓝 (1:ℂ))
  simpa only [Function.comp_def,Complex.ofReal_zero,mul_zero,Complex.exp_zero] using l

/-- The outer chart is geometric and independent of the spectral parameter. -/
def regularAt (h n b r:ℝ):Prop:=0<r ∧1/2<lapsePoly h n b r⁻¹ ∧r^2/2<black h n b r

theorem weightD_at {h n b r:ℝ} (z:ℂ) (R:regularAt h n b r):
    HasDerivAt (weight h n b z) (-(2*z)/(black h n b r:ℂ)*weight h n b z r) r:=by
  have u:=hasDerivAt_inv R.1.ne'
  have d:=((primitiveD h n b r⁻¹).comp r u).ofReal_comp
  apply ((d.const_mul (2*z)).cexp).congr_deriv
  have L:lapsePoly h n b r⁻¹≠0:=(lt_trans (by norm_num) R.2.1).ne'
  rw [polynomial _ _ _ R.1.ne'];unfold integrand;rw [max_eq_right R.2.1.le];unfold weight
  simp only [Function.comp_apply];push_cast;field_simp [Complex.ofReal_ne_zero.mpr R.1.ne',Complex.ofReal_ne_zero.mpr L] <;>ring

theorem weightD (h n b:ℝ) (z:ℂ):∀ᶠr:ℝ in atTop,
    HasDerivAt (weight h n b z) (-(2*z)/(black h n b r:ℂ)*weight h n b z r) r:=
  (eventually_regular h n b).mono (fun _ R=>weightD_at z R)

theorem flux_system_at {h n b r:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H) (hr:h<r) (R:regularAt h n b r):
    HasDerivAt (J h n b z H) (2*z*r*weight h n b z r*H r) r ∧
      deriv H r=J h n b z H r/(weight h n b z r*(r:ℂ)^2*(black h n b r:ℂ)):=by
  have w:=weightD_at z R
  have d:HasDerivAt (fun x:ℝ=>(x:ℂ)^2) (2*(r:ℂ)) r:=by
    simpa using ((hasDerivAt_pow 2 r).ofReal_comp)
  obtain ⟨y,dy,e⟩:=S r hr
  have dr:=(metric_jets (hp.trans hr) h n b).1.ofReal_comp
  have non:0<black h n b r:=lt_trans (div_pos (sq_pos_of_pos R.1) (by norm_num)) R.2.2
  have bn:=Complex.ofReal_ne_zero.mpr non.ne'
  have rn:=Complex.ofReal_ne_zero.mpr R.1.ne'
  have wn:weight h n b z r≠0:=Complex.exp_ne_zero _
  constructor
  · apply (((w.fun_mul d).fun_mul dr).fun_mul dy.hasDerivAt).congr_deriv
    unfold ef at e;push_cast at e
    linear_combination (norm:=field_simp [bn] <;>ring) weight h n b z r*e
  · unfold J;field_simp [bn,rn,wn]

theorem flux_system {h n b:ℝ} {z:ℂ} {H:ℝ→ℂ} (hp:0<h) (S:shell h n b z H):
    ∀ᶠr:ℝ in atTop,HasDerivAt (J h n b z H) (2*z*r*weight h n b z r*H r) r ∧
      deriv H r=J h n b z H r/(weight h n b z r*(r:ℂ)^2*(black h n b r:ℂ)):=by
  filter_upwards [eventually_gt_atTop h,eventually_regular h n b] with r hr R using flux_system_at hp S hr R

end UV
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.MagneticShear.TensorEnergy
