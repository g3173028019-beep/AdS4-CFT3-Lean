import AdS4CFT3.HydroElectricRNDyonicDCThermopower
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
/-!
# The fixed-density heat capacity and DC energy diffusivity at finite B

The temperature is varied while both the boundary electric density and
external magnetic induction are held fixed. The local inverse of the
actual horizon-temperature relation exists; the derivative defining
the heat capacity below is taken on that inverse, not at fixed chemical
potential. Combining it with the longitudinal horizon conductivity gives
the calorimetric ratio D_E. This is not an identification with the mixed
finite-density MHD quasinormal eigenvalue. Compare arXiv:2203.02642,
eqs. (3.18),(3.19).
-/
noncomputable section
set_option maxHeartbeats 320000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
namespace Caloric
open DCExperiment Membrane

def a (h n b:ℝ):ℝ:=(n^2+b^2)/(4*h^4)
def tempSlope (h n b:ℝ):ℝ:=3*(1+a h n b)/(4*Real.pi)
def capacity (h n b:ℝ):ℝ:=temperature h n b*(8*Real.pi*h)/tempSlope h n b
def energyDiffusion (h n b:ℝ):ℝ:=kLong (entropy h) (temperature h n b) n b/capacity h n b

theorem nonnegative_a {h:ℝ} (hp:0<h) (n b:ℝ):0≤a h n b:=by unfold a;positivity
theorem positive_tempSlope {h:ℝ} (hp:0<h) (n b:ℝ):0<tempSlope h n b:=by
  unfold tempSlope;have:=nonnegative_a hp n b;positivity

theorem strict_temperature {h:ℝ} (hp:0<h) (n b:ℝ):
    HasStrictDerivAt (fun y=>temperature y n b) (tempSlope h n b) h:=by
  have H:HasStrictDerivAt (fun y:ℝ=>y) 1 h:=hasStrictDerivAt_id h
  have N:=hasStrictDerivAt_const h (n^2+b^2)
  apply (((H.const_mul 3).fun_sub (N.fun_div ((H.fun_pow 3).const_mul 4) (by positivity))).div_const (4*Real.pi)).congr_deriv
  unfold tempSlope a;field_simp [hp.ne',Real.pi_ne_zero] <;>ring

theorem canonical_chart {h:ℝ} (hp:0<h) (n b:ℝ):
    let T:=temperature h n b
    ∃g:ℝ→ℝ, g T=h ∧ (∀ᶠ t in 𝓝 T, temperature (g t) n b=t) ∧
      (∀ᶠ r in 𝓝 h,g (temperature r n b)=r) ∧ HasDerivAt g (tempSlope h n b)⁻¹ T ∧
      T*deriv (fun t=>entropy (g t)) T=capacity h n b:=by
  let f:=fun y=>temperature y n b
  let d:=tempSlope h n b
  have F:HasStrictDerivAt f d h:=strict_temperature hp n b
  have z:d≠0:=(positive_tempSlope hp n b).ne'
  let g:=F.localInverse f d h z
  have left:=F.eventually_left_inverse z
  have G:HasDerivAt g d⁻¹ (f h):=(F.to_localInverse z).hasDerivAt
  have gh:g (f h)=h:=left.self_of_nhds
  refine ⟨g,gh,F.eventually_right_inverse z,left,G,?_⟩
  have ds:HasDerivAt (fun t=>entropy (g t)) (8*Real.pi*h*d⁻¹) (f h):=by
    apply ((G.fun_pow 2).const_mul (4*Real.pi)).congr_deriv
    rw [gh];ring
  rw [ds.deriv];unfold capacity;dsimp only [d,f];ring

theorem stable {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b):0<capacity h n b:=by
  unfold capacity;exact div_pos (mul_pos hot (by positivity)) (positive_tempSlope hp n b)

theorem mass_identity {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (bn:b≠0):
    energyDiffusion h n b=3*mass h n b/(2*(n^2+b^2)):=by
  have d:tempSlope h n b≠0:=(positive_tempSlope hp n b).ne'
  have q:n^2+b^2≠0:=(positive_resistance bn n).ne'
  unfold energyDiffusion kLong capacity entropy resistance
  field_simp [hot.ne',hp.ne',Real.pi_ne_zero,d,q]
  unfold tempSlope a mass;field_simp [hp.ne',Real.pi_ne_zero] <;>ring

theorem temperature_factor {h:ℝ} (hp:0<h) (n b:ℝ):
    temperature h n b=h*(3-a h n b)/(4*Real.pi):=by
  unfold temperature a;field_simp [hp.ne',Real.pi_ne_zero] <;>ring

theorem hot_interval {h n b:ℝ} (hp:0<h):0<temperature h n b ↔ a h n b<3:=by
  rw [temperature_factor hp n b,div_pos_iff_of_pos_right (by positivity),mul_pos_iff_of_pos_left hp,sub_pos]

/-- The conventional planar RN shock-wave scales are inputs to this comparison. -/
def butterflySq (h T:ℝ):ℝ:=Real.pi*T/h
def lyapunov (T:ℝ):ℝ:=2*Real.pi*T
def chaosTimeLength (h T:ℝ):ℝ:=butterflySq h T/lyapunov T

theorem chaos_scale {h T:ℝ} (hp:0<h) (tp:0<T):
    chaosTimeLength h T=1/(2*h):=by
  unfold chaosTimeLength butterflySq lyapunov;field_simp [hp.ne',tp.ne',Real.pi_ne_zero]

theorem excess {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (bn:b≠0):
    energyDiffusion h n b/chaosTimeLength h (temperature h n b)=1+(3-a h n b)/(4*a h n b):=by
  have q:n^2+b^2≠0:=(positive_resistance bn n).ne'
  rw [mass_identity hp hot bn,chaos_scale hp hot]
  unfold mass a;field_simp [hp.ne',q] <;>ring

theorem strict_bound {h n b:ℝ} (hp:0<h) (hot:0<temperature h n b) (bn:b≠0):
    chaosTimeLength h (temperature h n b)<energyDiffusion h n b:=by
  have ap:0<a h n b:=div_pos (positive_resistance bn n) (by positivity)
  have gap:0<3-a h n b:=sub_pos.mpr ((hot_interval hp).mp hot)
  have q:=div_pos gap (mul_pos (by norm_num : (0:ℝ)<4) ap)
  have cp:0<chaosTimeLength h (temperature h n b):=by rw [chaos_scale hp hot];positivity
  apply (one_lt_div cp).mp;rw [excess hp hot bn];linarith

theorem cold_approach : Tendsto (fun a:ℝ=>1+(3-a)/(4*a)) (𝓝[<] 3) (𝓝 1):=by
  apply Filter.Tendsto.mono_left _ nhdsWithin_le_nhds
  convert (show ContinuousAt (fun a:ℝ=>1+(3-a)/(4*a)) 3 by fun_prop (disch:=norm_num)).tendsto using 1 <;>norm_num

end Caloric
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
