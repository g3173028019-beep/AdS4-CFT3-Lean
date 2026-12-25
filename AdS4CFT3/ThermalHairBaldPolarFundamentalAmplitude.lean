import AdS4CFT3.ThermalHairBaldPolarEnds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Closed ingoing amplitude and its two true radial ends

Writing the elementary master as exp(zτ) exp[z log(1+1/r)] visibly
separates the advanced horizon phase and a nowhere-vanishing smooth
radial factor. It equals (1−1/r²)^(z/2) on the open exterior without
choosing a logarithm of a complex radial variable.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
open Set Filter Complex
open scoped Topology

def smooth (z : ℂ) (r : ℝ) :=Complex.exp (z*(Real.log (1+1/r):ℂ))
def amplitude (z : ℂ) (r : ℝ) :=phase z r*smooth z r

theorem smooth_jet (z : ℂ) {r : ℝ} (e : 1<r) :
    HasDerivAt (smooth z) (-z*smooth z r/((r:ℂ)*((r:ℂ)+1))) r := by
  have rr:r≠0:=by linarith
  have j:HasDerivAt (fun r : ℝ=>1+1/r) (-1/r^2) r:=by
    apply ((((hasDerivAt_const r 1).fun_div (hasDerivAt_id' r) rr).const_add 1)).congr_deriv;ring
  have p:0<r:=by linarith
  have l:=j.log (by positivity : 1+1/r≠0)
  apply ((l.ofReal_comp.const_mul z).cexp).congr_deriv
  have rn:=nonzero_radius e;have a : (r:ℂ)+1≠0:=by exact_mod_cast (show r+1≠0 by linarith)
  have b:1+1/(r:ℂ)≠0:=by exact_mod_cast (show 1+1/r≠0 by positivity)
  dsimp [smooth];push_cast;field_simp [rn,a,b] <;> ring

theorem amplitude_jet (z : ℂ) {r : ℝ} (er : 1<r) :
    HasDerivAt (amplitude z) (z*amplitude z r/((r:ℂ)*f r)) r := by
  have g:=(((tortoise_jet er).ofReal_comp.const_mul z).cexp).fun_mul (smooth_jet z er)
  apply g.congr_deriv
  have rn:=nonzero_radius er;have fnz:=speed_nonzero er
  have a : (r:ℂ)+1≠0:=by exact_mod_cast (show r+1≠0 by linarith)
  change (phase z r*(z*((1/(r^2-1):ℝ):ℂ)))*smooth z r+phase z r*(-z*smooth z r/((r:ℂ)*((r:ℂ)+1)))=_
  push_cast;unfold amplitude;change _=z*(phase z r*smooth z r)/((r:ℂ)*f r)
  change (↑r:ℂ)^2-1≠0 at fnz
  dsimp [f];field_simp [rn,a,fnz] <;> ring

theorem amplitude_exact (z : ℂ) {r : ℝ} (e : 1<r) :
    amplitude z r=Complex.exp ((z/2)*(Real.log (1-1/r^2):ℂ)) := by
  have r0:0<r:=by linarith
  have a:0<r-1:=by linarith
  have b:0<r+1:=by linarith
  have t:1+1/r=(r+1)/r:=by field_simp [r0.ne']
  have u:1-1/r^2=(r-1)*(r+1)/r^2:=by field_simp [r0.ne'];ring
  unfold amplitude phase smooth tortoise
  rw [←Complex.exp_add]
  congr 1
  rw [t,u,Real.log_div b.ne' r0.ne',Real.log_div (mul_ne_zero a.ne' b.ne') (pow_ne_zero _ r0.ne'),
    Real.log_mul a.ne' b.ne',Real.log_pow]
  push_cast;ring

theorem smooth_tip (z : ℂ) : Tendsto (smooth z) (𝓝[>]1) (𝓝 (Complex.exp (z*(Real.log 2:ℂ)))) := by
  have x:Tendsto (fun r : ℝ=>r) (𝓝[>](1:ℝ)) (𝓝 1):=tendsto_id.mono_left nhdsWithin_le_nhds
  have h:Tendsto (fun r : ℝ=>1+1/r) (𝓝[>]1) (𝓝 2):=by
    simpa only [one_div,inv_one,one_add_one_eq_two] using (x.inv₀ one_ne_zero).const_add 1
  have L:=(Real.continuousAt_log (x:=2) (by norm_num)).tendsto.comp h
  exact Complex.continuous_exp.continuousAt.tendsto.comp (((Complex.continuous_ofReal.tendsto _).comp L).const_mul z)

theorem amplitude_infinity (z : ℂ) : Tendsto (amplitude z) atTop (𝓝 1) := by
  have v:Tendsto (fun r : ℝ=>1-1/r^2) atTop (𝓝 1):=by
    apply (show Tendsto (fun r : ℝ=>1-(r⁻¹)^2) atTop (𝓝 1) by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_inv_atTop_zero (𝕜:=ℝ)).pow 2)).congr'
    filter_upwards with r;simp [one_div,inv_pow]
  have L:=(Real.continuousAt_log (x:=1) one_ne_zero).tendsto.comp v
  have B:=Complex.continuous_exp.continuousAt.tendsto.comp (((Complex.continuous_ofReal.tendsto _).comp L).const_mul (z/2))
  apply (show Tendsto (fun r : ℝ=>Complex.exp ((z/2)*(Real.log (1-1/r^2):ℂ))) atTop (𝓝 1) by simpa [Function.comp_def] using B).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r e using (amplitude_exact z e).symm

theorem amplitude_nonzero (z : ℂ) (r : ℝ) : amplitude z r≠0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

#print axioms amplitude_jet
#print axioms amplitude_exact
#print axioms amplitude_infinity
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Bald
