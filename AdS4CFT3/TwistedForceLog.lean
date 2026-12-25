import AdS4CFT3.TwistedDilog
/-! # Both real and imaginary parts of the microscopic logarithm
On the interior disk the Fourier coefficients are controlled; outside it
the logarithmic modulus has a radial linear term. Together with the
argument reflection this fixes both components of the finite Bethe force. -/
noncomputable section
namespace AdS4CFT3.Twisted.RadialBethe
open Filter Set Complex MeasureTheory
open scoped Topology
def realLog (θ t:ℝ):ℝ:= -Real.log ‖node θ t‖
private theorem phase_exp (θ:ℝ):phase θ=Complex.exp ((θ:ℂ)*I):=by
  unfold phase;rw [Complex.ofReal_cos,Complex.ofReal_sin,Complex.exp_mul_I]
@[simp] theorem norm_phase (θ:ℝ):‖phase θ‖=1:=by rw [phase_exp,Complex.norm_exp];simp
private theorem node_flip (θ t:ℝ):
    node θ t= -(Real.exp t:ℂ)*phase θ*starRingEnd ℂ (node θ (-t)):=by
  have he:(Real.exp t:ℂ)*(Real.exp (-t):ℂ)=1:=by
    exact_mod_cast (show Real.exp t*Real.exp (-t)=1 by rw [←Real.exp_add];simp)
  have hp:phase θ*starRingEnd ℂ (phase θ)=1:=by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_phase];norm_num
  unfold node;rw [map_sub,map_one,map_mul,Complex.conj_ofReal];linear_combination -(phase θ*starRingEnd ℂ (phase θ))*he-hp
theorem modulus_flip (θ t:ℝ):‖node θ t‖=Real.exp t*‖node θ (-t)‖:=by
  rw [node_flip θ t,norm_mul,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,norm_phase,
    Complex.norm_conj,mul_one]
theorem real_log_reflection {θ t:ℝ}(hn:node θ (-t)≠0):
    realLog θ t=realLog θ (-t)-t:=by
  unfold realLog;rw [modulus_flip,Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hn),Real.log_exp];ring
theorem real_log_series {θ s:ℝ}(hs:s<0):
    HasSum (fun n:ℕ=>Real.cos (n*θ)/(n:ℝ)*Real.exp (n*s)) (realLog θ s):=by
  let z:ℂ:=(Real.exp s:ℂ)*phase θ
  have hz:‖z‖<1:=by dsimp [z];rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,norm_phase,mul_one];exact Real.exp_lt_one_iff.mpr hs
  have ht:=Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hz)
  have term (n:ℕ):(z^n/(n:ℂ)).re= Real.cos (n*θ)/(n:ℝ)*Real.exp (n*s):=by
    have hn:phase θ^n=phase (n*θ):=by rw [phase_exp,phase_exp,←Complex.exp_nat_mul];push_cast;congr 1;ring
    dsimp only [z];rw [Complex.div_natCast_re,mul_pow,hn,←Complex.ofReal_pow,←Real.exp_nat_mul]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,phase_re];ring
  simp_rw [term] at ht;simpa only [Complex.neg_re,Complex.log_re,realLog,node,z] using ht
theorem nSlit_public {θ:ℝ}(hθ:θ∈Set.Ioo 0 (2*Real.pi))(t:ℝ):node θ t∈Complex.slitPlane:=by
  rw [Complex.mem_slitPlane_iff];by_cases h:Real.sin θ=0
  · left;rw [node_re];have hc:Real.cos θ<1:=by
      have hs:=Real.sin_pos_of_pos_of_lt_pi (x:=θ/2) (by linarith [hθ.1]) (by linarith [hθ.2])
      have hcos:=Real.cos_two_mul (θ/2);rw [show 2*(θ/2)=θ by ring] at hcos
      nlinarith [Real.sin_sq_add_cos_sq (θ/2),sq_pos_of_pos hs]
    have hs:=Real.sin_sq_add_cos_sq θ;rw [h] at hs
    have he:Real.cos θ= -1:=by nlinarith
    rw [he];nlinarith [Real.exp_pos t]
  · right;rw [node_im];exact mul_ne_zero (neg_ne_zero.mpr (Real.exp_ne_zero t)) h
theorem cont_real_log {θ t:ℝ}(h:node θ t≠0):ContinuousAt (fun a:ℝ=>realLog a t) θ:=by
  have hφ:Continuous phase:=by unfold phase;fun_prop
  have hz:Continuous (fun a=>node a t):=continuous_const.sub (continuous_const.mul hφ)
  have HH:ContinuousAt (Real.log ∘ (fun a:ℝ=>‖node a t‖)) θ:=
    ContinuousAt.comp (f:=fun a:ℝ=>‖node a t‖) (Real.continuousAt_log (norm_ne_zero_iff.mpr h)) hz.continuousAt.norm
  exact HH.neg
theorem cont_im_log {θ t:ℝ}(h:node θ t∈Complex.slitPlane):ContinuousAt (fun a:ℝ=>logSlope a t) θ:=by
  have hφ:Continuous phase:=by unfold phase;fun_prop
  have hz:Continuous (fun a=>node a t):=continuous_const.sub (continuous_const.mul hφ)
  have HH:ContinuousAt (Complex.arg ∘ (fun a:ℝ=>node a t)) θ:=
    ContinuousAt.comp (f:=fun a:ℝ=>node a t) (Complex.continuousAt_arg h) hz.continuousAt
  exact HH.neg
#print axioms real_log_reflection
end AdS4CFT3.Twisted.RadialBethe

