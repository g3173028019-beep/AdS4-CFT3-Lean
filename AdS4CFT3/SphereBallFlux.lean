import AdS4CFT3.SphereFunkHecke
import AdS4CFT3.ScalarKernelMass
import AdS4CFT3.RieszFourier
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! General-mass alternate Poisson kernel on a radial geodesic of the AdS₄ ball.
A true derivative of the bulk convolution becomes a normalized approximate
identity; its weighted UV flux is exactly local and its trace is Riesz-nonlocal. -/
namespace AdS4CFT3.Scalar.SphereFlow
open AdS4CFT3.CFT Real MeasureTheory Set Filter
open scoped Topology
noncomputable section

def subPoisson (d:ℝ)(f:E3→ℝ)(z:ℝ):ℝ:=∫y:E3,(‖y‖^2+z^2)^(-d)*f y
def traceRiesz (d:ℝ)(f:E3→ℝ):ℝ:=∫y:E3,Riesz.power d y*f y

private theorem subD {d z:ℝ}(hd:0<d)(hz:0<z){f:E3→ℝ}(hf:Integrable f):HasDerivAt (subPoisson d f)
    (∫y:E3,(-2*d*z)*(‖y‖^2+z^2)^(-d-1)*f y) z:=by
  let F:=fun t:ℝ=>fun y:E3=>(‖y‖^2+t^2)^(-d)*f y
  let D:=fun t:ℝ=>fun y:E3=>(-2*d*t)*(‖y‖^2+t^2)^(-d-1)*f y
  let K:=4*d*z*((z/2)^2)^(-d-1)
  have mF (t:ℝ):AEStronglyMeasurable (F t) volume:=(show Measurable (fun y:E3=>(‖y‖^2+t^2)^(-d)) by fun_prop).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have mD (t:ℝ):AEStronglyMeasurable (D t) volume:=(show Measurable (fun y:E3=>(-2*d*t)*(‖y‖^2+t^2)^(-d-1)) by fun_prop).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hI:Integrable (F z):=by
    apply (hf.norm.const_mul ((z^2)^(-d))).mono' (mF z);filter_upwards with y
    change |(‖y‖^2+z^2)^(-d)*f y|≤(z^2)^(-d)*‖f y‖;rw[abs_mul,abs_of_nonneg (rpow_nonneg (by positivity) _)];exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos (sq_pos_of_pos hz) (by linarith[sq_nonneg ‖y‖]) (by linarith)) (abs_nonneg _)
  have hB:∀ᵐ y:E3 ∂volume,∀ t∈Ioo (z/2) (2*z),‖D t y‖≤K*‖f y‖:=by
    filter_upwards with y;intro t ht;have hp:0<t:=by linarith[ht.1]
    have pw:(‖y‖^2+t^2)^(-d-1)≤((z/2)^2)^(-d-1):=rpow_le_rpow_of_nonpos (sq_pos_of_pos (by linarith)) (by nlinarith [sq_nonneg ‖y‖,mul_nonneg (sub_pos.mpr ht.1).le (show 0≤t+z/2 by linarith)]) (by linarith)
    change |(-2*d*t)*(‖y‖^2+t^2)^(-d-1)*f y|≤K*‖f y‖
    rw[abs_mul,abs_mul,abs_of_nonpos (by nlinarith[mul_pos hd hp] : -2*d*t≤0),abs_of_nonneg (rpow_nonneg (by positivity) _)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _);unfold K
    exact mul_le_mul (by nlinarith[mul_pos hd (sub_pos.mpr ht.2)] : -(-2*d*t)≤4*d*z) pw (rpow_nonneg (by positivity) _) (by positivity)
  have hD:∀ᵐ y:E3 ∂volume,∀ t∈Ioo (z/2) (2*z),HasDerivAt (fun x=>F x y) (D t y) t:=by
    filter_upwards with y;intro t ht;have hp:0<t:=by linarith[ht.1]
    have Z:‖y‖^2+t^2≠0:=by positivity
    have j:HasDerivAt (fun u:ℝ=>‖y‖^2+u^2) (2*t) t:=by simpa using (hasDerivAt_pow 2 t).const_add (‖y‖^2)
    have H:=((j.rpow_const (p:= -d) (Or.inl Z)).mul_const (f y))
    apply H.congr_deriv;unfold D;ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D) (bound:=fun y=>K*‖f y‖) (Ioo_mem_nhds (by linarith) (by linarith)) (Eventually.of_forall mF) hI (mD z) hB (hf.norm.const_mul K) hD).2

/-- Exact at every positive bulk depth: differentiation switches dimensions d→d+1,
placing the result on the approximate-identity side exactly for d>1/2. -/
theorem subPoisson_flux {d z:ℝ}(hd:1/2<d)(hz:0<z){f:E3→ℝ}(hf:Integrable f):
    -z^(2*d-2)*deriv (subPoisson d f) z=2*d*kernelMass (d+1)*(∫y:E3,boundaryPeak (d+1) z 0 y*f y):=by
  have hk:=kernelMass_pos (show 3/2<d+1 by linarith)
  rw[(subD (by linarith : 0<d) hz hf).deriv,←integral_const_mul,←integral_const_mul]
  apply integral_congr_ae;filter_upwards with y
  have hp:0<‖y‖^2+z^2:=by positivity
  unfold boundaryPeak;rw[scalarBulkKernel_formula (d+1) hz,dist_zero_left,div_rpow hz.le hp.le]
  have Z:z^(d+1-3)*z^(d+1)=z^(2*d-2)*z:=by rw[←rpow_add hz,←rpow_add_one hz.ne'];congr 1;ring
  rw[show -d-1= -(d+1) by ring,rpow_neg hp.le]
  calc
    _=2*d*(z^(2*d-2)*z)*((‖y‖^2+z^2)^(d+1))⁻¹*f y:=by ring
    _=_:=by rw[←Z];field_simp[hk.ne',(rpow_pos_of_pos hp (d+1)).ne'] <;> ring

/-- The rescaling f incorporates the stereographic conformal factor and angular
harmonic on S³. Lebesgue measure in ℝ³ comes from the unit sphere's Haar probability. -/
def ballSource (d:ℝ)(f:E3→ℝ)(z:ℝ):ℝ:=4/π^2*(4:ℝ)^(-d)*subPoisson d f (z/2)
def sphereFlux (d:ℝ):ℝ:=d*kernelMass (d+1)/π^2

theorem ball_flux_limit {d:ℝ}(hd:1/2<d){f:E3→ℝ}(hf:Integrable f)(h0:ContinuousAt f 0):
    Tendsto (fun z:ℝ=> -z^(2*d-2)*deriv (ballSource d f) z) (𝓝[>]0) (𝓝 (sphereFlux d*f 0)):=by
  have H:=boundary_source_recovered (d:=d+1) (by linarith) hf h0
  have hhalf:Tendsto (fun z:ℝ=>z/2) (𝓝[>]0) (𝓝[>]0):=(tendsto_nhdsWithin_iff.mpr ⟨by simpa using (continuous_id.div_const (2:ℝ)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0)),by filter_upwards[self_mem_nhdsWithin] with z hz using div_pos (show 0<z from hz) (by norm_num : (0:ℝ)<2)⟩)
  apply ((H.comp hhalf).const_mul (sphereFlux d)).congr'
  filter_upwards[self_mem_nhdsWithin] with z hz
  have zp:0<z:=hz;have yp:0<z/2:=by positivity
  have A:HasDerivAt (fun x:ℝ=>x/2) (1/2) z:=(hasDerivAt_id z).div_const 2
  have V:=((subD (by linarith : 0<d) yp hf).differentiableAt.hasDerivAt.comp z A).const_mul (4/π^2*(4:ℝ)^(-d))
  have eq:deriv (ballSource d f) z=4/π^2*(4:ℝ)^(-d)*(deriv (subPoisson d f) (z/2)*(1/2)):=V.deriv
  have K:=subPoisson_flux hd yp hf
  have S:(4:ℝ)^(-d)*z^(2*d-2)=((z/2)^(2*d-2))/4:=by
    have M:(4:ℝ)^(-d)=(2:ℝ)^(-2*d):=by rw[show (4:ℝ)=(2:ℝ)^((2:ℝ)) by norm_num,←rpow_mul (by norm_num : (0:ℝ)≤2)];congr 1;ring
    have Q:(2:ℝ)^(2*d-2)*(2:ℝ)^(-2*d)=(4:ℝ)⁻¹:=by rw[←rpow_add (by norm_num : (0:ℝ)<2),show 2*d-2+(-2*d)= -(2:ℝ) by ring,rpow_neg (by norm_num : (0:ℝ)≤2)];norm_num
    have Q':(2:ℝ)^(-2*d)=(4:ℝ)⁻¹/(2:ℝ)^(2*d-2):=by apply (eq_div_iff (rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).ne').2;rw[mul_comm];exact Q
    rw[M,Q',div_rpow zp.le (by norm_num : (0:ℝ)≤2)];ring
  dsimp only[Function.comp_apply];rw[eq];unfold sphereFlux
  calc
    _ = (2*d*kernelMass (d+1)*(∫y:E3,boundaryPeak (d+1) (z/2) 0 y*f y))/(2*π^2) :=by ring
    _ = -(2/π^2*((z/2)^(2*d-2)/4))*deriv (subPoisson d f) (z/2) :=by rw[←K];ring
    _ = _ :=by rw[←S];ring

theorem sphereFlux_gamma {d:ℝ}(hd:1/2<d):sphereFlux d=Gamma (d-1/2)/(sqrt π*Gamma d):=by
  have hD:0<d:=by linarith
  unfold sphereFlux;rw[kernelMass_gamma (by linarith : 3/2<d+1),show d+1-3/2=d-1/2 by ring,Gamma_add_one hD.ne',sqrt_eq_rpow]
  have H:π^(3/2:ℝ)*π^(1/2:ℝ)=π^2:=by rw [←rpow_add pi_pos,show (3/2:ℝ)+1/2=2 by ring];norm_num
  rw[←H];field_simp[hD.ne',(Gamma_pos_of_pos hD).ne',(rpow_pos_of_pos pi_pos (1/2:ℝ)).ne',(rpow_pos_of_pos pi_pos (3/2:ℝ)).ne'] <;> ring

/-- At subcritical exponent the leading trace is the genuine nonlocal Riesz
integral. Locally bounded L¹ sources cover the stereographic spherical harmonics.
The second, weighted UV datum was independently shown to equal f(0). -/
theorem subPoisson_trace {d:ℝ}(hd:0<d)(hD:d<3/2){f:E3→ℝ}(hf:Integrable f){B:ℝ}(hB:∀y,|f y|≤B):
    Tendsto (subPoisson d f) (𝓝[>]0) (𝓝 (traceRiesz d f)):=by
  let F:=fun z:ℝ=>fun y:E3=>(‖y‖^2+z^2)^(-d)*f y
  let K:=fun y:E3=>Riesz.power d y*|f y|
  have H:=Riesz.integrable_power_mul hd hD hf.norm (fun y=>abs_nonneg (f y)) hB
  apply tendsto_integral_filter_of_dominated_convergence (F:=F) (f:=fun y=>Riesz.power d y*f y) K _ _ H _
  · exact Eventually.of_forall fun z=>(show Measurable (fun y:E3=>(‖y‖^2+z^2)^(-d)) by fun_prop).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards with z;filter_upwards[volume.ae_ne (0:E3)] with y hy
    have n:0<‖y‖:=norm_pos_iff.mpr hy;change |(‖y‖^2+z^2)^(-d)*f y|≤Riesz.power d y*|f y|
    rw[abs_mul,abs_of_nonneg (rpow_nonneg (by positivity) _)];apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    calc
      _≤(‖y‖^2)^(-d):=rpow_le_rpow_of_nonpos (sq_pos_of_pos n) (by linarith[sq_nonneg z]) (by linarith)
      _=Riesz.power d y:=by unfold Riesz.power;rw[←rpow_natCast ‖y‖ 2,←rpow_mul n.le];norm_num
  · filter_upwards[volume.ae_ne (0:E3)] with y hy;have n:0<‖y‖:=norm_pos_iff.mpr hy
    have E:(‖y‖^2)^(-d)=Riesz.power d y:=by unfold Riesz.power;rw[←rpow_natCast ‖y‖ 2,←rpow_mul n.le];norm_num
    have h:ContinuousAt (fun z:ℝ=>(‖y‖^2+z^2)^(-d)*f y) 0:=by
      apply ContinuousAt.mul_const;apply ContinuousAt.rpow_const (continuousAt_const.add (continuousAt_id.pow 2));left;simp[n.ne']
    simpa only[F,zero_pow (by decide : 2≠0),add_zero,E] using h.continuousWithinAt.tendsto (s:=Ioi 0)

#print axioms subPoisson_flux
#print axioms ball_flux_limit
#print axioms sphereFlux_gamma
end
end AdS4CFT3.Scalar.SphereFlow
