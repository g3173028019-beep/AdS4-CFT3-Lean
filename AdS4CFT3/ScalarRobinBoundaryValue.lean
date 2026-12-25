import AdS4CFT3.ScalarRobinCovariance
import AdS4CFT3.ScalarRobinLorentz

/-! Uniform limiting absorption and Lorentz invariance of the retarded
boundary multiplier, including the light cone. The uniform bound is a
global principal-power sector estimate, not a formal i0 prescription. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real MeasureTheory Set Filter
open scoped Topology SchwartzMap
noncomputable section

def clearance (s f:ℝ):ℝ:=f*√((1+cos (π*s))/2)
theorem clearance_pos {s f:ℝ}(hs:0<s)(ht:s<1)(hf:0<f):0<clearance s f := by
  apply mul_pos hf;apply sqrt_pos.mpr
  have H:=cos_lt_cos_of_nonneg_of_le_pi (mul_pos pi_pos hs).le (le_refl π) (mul_lt_of_lt_one_right pi_pos ht)
  rw[cos_pi] at H;linarith

theorem principal_response_bound {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(z:ℂ):
    ‖response s f c z‖≤1/clearance s f := by
  let a:=z.arg*s;let θ:=π*s;let r:=c*‖z‖^s;let C:=cos θ;let b:=(1+C)/2
  have hr:0≤r:=mul_nonneg hc.le (rpow_nonneg (norm_nonneg z) _)
  have harg:|a|≤θ:=by unfold a θ;rw[abs_mul,abs_of_pos hs];exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi _) hs.le
  have hcos:C≤cos a:=by
    have h:=cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a) (mul_lt_of_lt_one_right pi_pos ht).le harg
    simpa only[Real.cos_abs] using h
  have hCN:0≤1-C:=sub_nonneg.mpr (cos_le_one _)
  have hb:0<b:=by
    have H:=cos_lt_cos_of_nonneg_of_le_pi (mul_pos pi_pos hs).le (le_refl π) (mul_lt_of_lt_one_right pi_pos ht)
    rw[cos_pi] at H;unfold b C θ;linarith
  let D:ℂ:=(f:ℂ)+(c:ℂ)*z^(s:ℂ)
  have hRe:D.re=f+r*cos a:=by simp only[D,r,a,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.cpow_ofReal_re];ring
  have hIm:D.im=r*sin a:=by simp only[D,r,a,Complex.add_im,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,zero_add,Complex.cpow_ofReal_im];ring
  have hEq:‖D‖^2=(f+r)^2*b+(1-C)/2*(f-r)^2+2*f*r*(cos a-C):=by
    rw[←Complex.normSq_eq_norm_sq,Complex.normSq_apply,hRe,hIm];unfold b
    linear_combination r^2*(sin_sq_add_cos_sq a)
  have hR:f^2≤(f+r)^2:=sq_le_sq₀ hf.le (add_nonneg hf.le hr) |>.2 (le_add_of_nonneg_right hr)
  have hSq:(clearance s f)^2≤‖D‖^2:=by
    rw[hEq,clearance,mul_pow,show (1+cos (π*s))/2=b from rfl,sq_sqrt hb.le]
    linarith[mul_le_mul_of_nonneg_right hR hb.le,mul_nonneg (show 0≤(1-C)/2 by linarith) (sq_nonneg (f-r)),mul_nonneg (mul_nonneg (by positivity : 0≤2*f) hr) (sub_nonneg.mpr hcos)]
  have H:clearance s f≤‖D‖:=(sq_le_sq₀ (clearance_pos hs ht hf).le (norm_nonneg _)).mp hSq
  change ‖D⁻¹‖≤_;rw[norm_inv,←one_div];exact one_div_le_one_div_of_le (clearance_pos hs ht hf) H

def boundaryResponse (s f c:ℝ)(k:Momentum):ℂ:=by
  classical
  exact if 0<massSquared k then
    cutValue s f c (massSquared k) (if k∈futureCone then -1 else 1)
  else ((1/(f+c*(-massSquared k)^s):ℝ):ℂ)

def shiftedResponse (s f c ε:ℝ)(k:Momentum):ℂ:=lorentzResponse s f c (‖k.2‖^2) ((k.1:ℂ)+(ε:ℂ)*Complex.I)

private theorem upper_vertical (E:ℝ):Tendsto (fun ε:ℝ=>(E:ℂ)+(ε:ℂ)*Complex.I) (𝓝[>]0) (𝓝[{z:ℂ|0<z.im}] (E:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · have H:Continuous (fun ε:ℝ=>(E:ℂ)+(ε:ℂ)*Complex.I):=by fun_prop
    simpa using (H.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε he;simpa using he

theorem limiting_absorption {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)(k:Momentum):
    Tendsto (fun ε=>shiftedResponse s f c ε k) (𝓝[>]0) (𝓝 (boundaryResponse s f c k)) := by
  let q:=‖k.2‖^2;let E:=k.1;have hq:0≤q:=sq_nonneg _
  by_cases hT:0<massSquared k
  · have h:=timelike_limit (q:=q) (E:=E) hs ht hc hq (sub_pos.mp hT) f
    have hi:(0<E)↔k∈futureCone:=by rw[future_iff];exact ⟨fun H=>⟨H,hT⟩,fun H=>H.1⟩
    unfold boundaryResponse;rw[if_pos hT,←hi];exact h.comp (upper_vertical E)
  · unfold boundaryResponse;rw[if_neg hT]
    by_cases h0:massSquared k=0
    · have hi:invariant q (E:ℂ)=0:=by unfold invariant;rw[←Complex.ofReal_pow,←Complex.ofReal_sub];exact_mod_cast (sub_eq_zero.mpr (sub_eq_zero.mp h0).symm)
      have hI:ContinuousAt (invariant q) (E:ℂ):=by unfold invariant;fun_prop
      have hp:ContinuousAt (fun w:ℂ=>w^(s:ℂ)) 0 := Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp)) (by simpa using hs)
      have hp':ContinuousAt (fun w:ℂ=>(invariant q w)^(s:ℂ)) (E:ℂ):=(hi.symm ▸ hp).comp hI
      have hF:ContinuousAt (lorentzResponse s f c q) (E:ℂ):=by
        apply ((continuousAt_const (y:=(f:ℂ))).add ((continuousAt_const (y:=(c:ℂ))).mul hp')).inv₀
        change (f:ℂ)+(c:ℂ)*(invariant q (E:ℂ))^(s:ℂ)≠0
        rw[hi,Complex.zero_cpow (by exact_mod_cast hs.ne')];simpa using (show (f:ℂ)≠0 by exact_mod_cast hf.ne')
      have hh:=hF.continuousWithinAt.tendsto.comp (upper_vertical E)
      have he:lorentzResponse s f c q (E:ℂ)=((1/(f+c*(-massSquared k)^s):ℝ):ℂ):=by unfold lorentzResponse response;rw[hi,h0,neg_zero,zero_rpow hs.ne',Complex.zero_cpow (by exact_mod_cast hs.ne')];simp
      rwa[he] at hh
    · have hQ:E^2<q:=sub_neg.mp (lt_of_le_of_ne (le_of_not_gt hT) h0)
      have h:= (spacelike_limit hs ht hf hc hQ).comp (upper_vertical E)
      have he:-massSquared k=q-E^2:=by unfold massSquared q E;ring
      rw[he];exact h

theorem invariant_boundary (L:Momentum≃L[ℝ]Momentum)(hL:∀k,massSquared (L k)=massSquared k)(hT:0<(L rest).1)(s f c:ℝ)(k:Momentum):
    boundaryResponse s f c (L k)=boundaryResponse s f c k := by
  unfold boundaryResponse;rw[hL,propext (lorentz_future_iff L hL hT k)]

/-- Strong distributional limiting absorption, in fact against *any*
absolutely integrable complex test, including the native Schwartz space. -/
theorem boundary_pair_limit {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c){φ:Momentum→ℂ}(hφ:Integrable φ):
    Tendsto (fun ε=>∫k:Momentum,φ k*shiftedResponse s f c ε k) (𝓝[>]0)
      (𝓝 (∫k:Momentum,φ k*boundaryResponse s f c k)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun k=>‖φ k‖*(1/clearance s f))
  · apply Eventually.of_forall;intro ε;apply hφ.aestronglyMeasurable.mul
    apply Measurable.aestronglyMeasurable;unfold shiftedResponse lorentzResponse response invariant;fun_prop
  · apply Eventually.of_forall;intro ε;apply Eventually.of_forall;intro k;rw[norm_mul]
    exact mul_le_mul_of_nonneg_left (principal_response_bound hs ht hf hc _) (norm_nonneg _)
  · exact hφ.norm.mul_const _
  · exact Eventually.of_forall (fun k=>tendsto_const_nhds.mul (limiting_absorption hs ht hf hc k))

#print axioms boundary_pair_limit
end
end AdS4CFT3.Scalar.RobinSpectral
