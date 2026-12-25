import AdS4CFT3.ThermalRobinPolygamma

/-! At the saturated BF mass the two powers coincide; setting s=0
in the old gamma ratio is incorrect. Remove its mass zero/pole pair
by gamma recurrence, then take the normalized genuine coalescence. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter
open scoped Topology
noncomputable section

def gammaJump (a w:ℂ):ℂ:=Complex.Gamma (a+w/2)/Complex.Gamma (a-w/2)
def massGerm (a b w:ℂ):ℂ:= -(gammaJump 1 (-2*w)*gammaJump a w*gammaJump b w)
def bfDatum (a b:ℂ):ℂ:=Complex.digamma 1-(Complex.digamma a+Complex.digamma b)/2
def bfResponse (k:ℝ)(ω:ℂ):ℂ:=bfDatum (aMode 0 k ω) (bMode 0 k ω)
lemma jump_zero {a:ℂ}(A:0<a.re):gammaJump a 0=1:=by simp [gammaJump,Complex.Gamma_ne_zero_of_re_pos A]
lemma jump_deriv {a:ℂ}(A:0<a.re):HasDerivAt (gammaJump a) (Complex.digamma a) 0:=by
  let G:=Complex.Gamma
  have H:HasDerivAt G (deriv G a) a:=(gamma_pos_analytic A).differentiableAt.hasDerivAt
  have D:HasDerivAt (fun z:ℂ=>z/2) (1/2) 0:=(hasDerivAt_id' (0:ℂ)).div_const 2
  have P:=H.comp_of_eq 0 (D.const_add a) (by simp : a=a+0/2)
  have M:=H.comp_of_eq 0 (D.const_sub a) (by simp : a=a-0/2)
  have N:G a≠0:=Complex.Gamma_ne_zero_of_re_pos A
  have V:=P.div M (by simpa only[Function.comp_apply,zero_div,sub_zero] using N)
  apply V.congr_deriv;simp only[Function.comp_apply,zero_div,sub_zero,add_zero]
  rw[Complex.digamma_def,logDeriv_apply];change _=deriv G a/G a
  field_simp[N];ring
lemma massGerm_zero {a b:ℂ}(A:0<a.re)(B:0<b.re):massGerm a b 0= -1:=by simp [massGerm,jump_zero A,jump_zero B,jump_zero (a:=1) (by norm_num)]
lemma massGerm_deriv {a b:ℂ}(A:0<a.re)(B:0<b.re):HasDerivAt (massGerm a b) (2*bfDatum a b) 0:=by
  have L:HasDerivAt (fun w:ℂ=> -2*w) (-2) 0:=by simpa only[mul_one] using (hasDerivAt_id' (0:ℂ)).const_mul (-2)
  have P:=(jump_deriv (a:=1) (by norm_num)).comp_of_eq 0 L (by simp)
  have V:=((P.mul (jump_deriv A)).mul (jump_deriv B)).neg
  apply V.congr_deriv;simp only[Pi.mul_apply,Function.comp_apply,mul_zero,jump_zero A,jump_zero B,jump_zero (a:=1) (by norm_num),one_mul,mul_one]
  unfold bfDatum;ring
lemma mass_coordinates (s k:ℝ)(ω:ℂ):
    aMode s k ω=aMode 0 k ω-(s:ℂ)/2 ∧ bMode s k ω=bMode 0 k ω-(s:ℂ)/2:=by
  unfold aMode bMode gaussA gaussB betaMinus;push_cast;constructor <;> ring
lemma massGerm_eq_green {s:ℝ}(S:0<s)(k:ℝ)(ω:ℂ):massGerm (aMode 0 k ω) (bMode 0 k ω) (s:ℂ)=green s k ω:=by
  let t:ℂ:=s;let a:=aMode 0 k ω;let b:=bMode 0 k ω
  have N:t≠0:=Complex.ofReal_ne_zero.mpr S.ne'
  have Q:Complex.Gamma (1-t)=(-t)*Complex.Gamma (-t):=by rw[show 1-t= -t+1 by ring,Complex.Gamma_add_one _ (neg_ne_zero.mpr N)]
  have J:Complex.Gamma (1+t)=t*Complex.Gamma t:=by rw[add_comm,Complex.Gamma_add_one _ N]
  have R:gammaJump 1 (-2*t)= - (Complex.Gamma (-t)/Complex.Gamma t):=by
    rw[gammaJump,show 1+ -2*t/2=1-t by ring,show 1- -2*t/2=1+t by ring,Q,J]
    rw[neg_mul,neg_div,mul_div_mul_left _ _ N]
  unfold massGerm green;rw[(mass_coordinates s k ω).1,(mass_coordinates s k ω).2]
  change -(gammaJump 1 (-2*t)*gammaJump a t*gammaJump b t)=Complex.Gamma (-t)/Complex.Gamma t*(Complex.Gamma (a-t/2+t)*Complex.Gamma (b-t/2+t))/(Complex.Gamma (a-t/2)*Complex.Gamma (b-t/2))
  rw[R,gammaJump,gammaJump,show a-t/2+t=a+t/2 by ring,show b-t/2+t=b+t/2 by ring];ring
lemma bf_half_slope {f:ℂ→ℂ}{d:ℂ}(F:HasDerivAt f (2*d) 0):
    Tendsto (fun s:ℝ=>(f (s:ℂ)-f 0)/(2*(s:ℂ))) (𝓝[>]0) (𝓝 d):=by
  have J:=F.tendsto_slope
  have Z:Tendsto (fun s:ℝ=>(s:ℂ)) (𝓝[>]0) (𝓝[≠](0:ℂ)):=by
    apply tendsto_nhdsWithin_iff.mpr;constructor
    · simpa only[Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi 0)
    · filter_upwards [self_mem_nhdsWithin] with s H;exact Complex.ofReal_ne_zero.mpr (show 0<s from H).ne'
  have V:=(J.comp Z).div_const 2;rw[show 2*d/2=d by ring] at V
  apply V.congr;intro s;rw[Function.comp_apply,slope_def_field,sub_zero];ring

/-- Scale convention Φ/r^(−3/2)∼−log(1/r)+B, unit logarithmic source.
The finite term is deduced as a limit of the true open-mass-window response;
the endpoint radial trace is a separate assertion. -/
theorem bf_transfer_coalescence {k:ℝ}{ω:ℂ}(W:0≤ω.im):
    Tendsto (fun s:ℝ=>(green s k ω+1)/(2*(s:ℂ))) (𝓝[>]0) (𝓝 (bfResponse k ω)):=by
  obtain ⟨V,T⟩:=upper_real_parts 0 k ω;have A:0<(aMode 0 k ω).re:=by rw[V];linarith
  have B:0<(bMode 0 k ω).re:=by rw[T];linarith
  apply (bf_half_slope (massGerm_deriv A B)).congr';filter_upwards [self_mem_nhdsWithin] with s H
  rw[massGerm_zero A B,sub_neg_eq_add,massGerm_eq_green (show 0<s from H)]
#print axioms bf_transfer_coalescence
end
end AdS4CFT3.Scalar.Thermal
