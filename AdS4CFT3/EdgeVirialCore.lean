import AdS4CFT3.StripEdgeLaw
import AdS4CFT3.DoubleRankFourier
/-! # Exact collision length for the dilute ABJM Cauchy gas
The two-particle deficit is the regulated observable 1−core, not the
log pair potential. Its integral is 2a coth a with removable value 2. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Virial
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def loss (a s:ℝ):=1-core a s
def length (a:ℝ):=if a=0 then 1 else a*cosh a/sinh a
def sp (s:ℝ):=log (1+exp s)
lemma sp_deriv (s:ℝ):HasDerivAt sp (sigmoid s) s:=by
  apply (((hasDerivAt_exp s).const_add 1).log (by positivity)).congr_deriv
  rw [sigmoid_def,exp_neg];field_simp [(exp_pos _).ne'] <;> ring
lemma sp_atBot:Tendsto sp atBot (𝓝 0):=by
  have h:=tendsto_exp_atBot.const_add 1
  have H:=h.log (by norm_num)
  change Tendsto (fun s:ℝ=>log (1+exp s)) atBot (𝓝 0)
  simpa only [add_zero,log_one] using H
lemma sp_split (s:ℝ):sp s=s+sp (-s):=by
  have H:1+exp s=exp s*(1+exp (-s)):=by rw [exp_neg];field_simp <;> ring
  unfold sp;rw [H,log_mul (exp_pos _).ne' (by positivity),log_exp]
lemma Vmass(t:ℝ):(∫s:ℝ,Two.V s t)=2*t:=by
  let F(s:ℝ):=sp (s+t)-sp (s-t)
  have hd(s:ℝ):HasDerivAt F (Two.V s t) s:=by
    simpa only [F,Two.V,mul_one,Function.comp_def,Pi.sub_def] using ((sp_deriv (s+t)).comp s ((hasDerivAt_id' s).add_const t)).sub
      ((sp_deriv (s-t)).comp s ((hasDerivAt_id' s).sub_const t))
  have hb:Tendsto F atBot (𝓝 0):=by
    simpa only [F,sub_zero,Function.comp_def,id_eq,sub_eq_add_neg,neg_zero,add_zero] using (sp_atBot.comp (tendsto_atBot_add_const_right _ t tendsto_id)).sub
      (sp_atBot.comp (tendsto_atBot_add_const_right _ (-t) tendsto_id))
  have ht:Tendsto F atTop (𝓝 (2*t)):=by
    have hA:Tendsto (fun s:ℝ=>sp (-(s+t))) atTop (𝓝 0):=sp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ t tendsto_id))
    have hB:Tendsto (fun s:ℝ=>sp (-(s-t))) atTop (𝓝 0):=sp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right _ (-t) tendsto_id))
    have H:=(hA.sub hB).const_add (2*t)
    simp only [sub_zero,add_zero] at H;apply H.congr;intro s;unfold F;rw [sp_split (s+t),sp_split (s-t)];ring
  simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto hd (Double.V_int t) hb ht
lemma loss_eq (a s:ℝ):loss a s=cosh a^2/(cosh s^2+sinh a^2):=by unfold loss core;ring
lemma loss_V {a:ℝ} (ha:a≠0) (s:ℝ):loss a s=(cosh a/sinh a)*Two.V (2*s) (2*a):=by
  rw [loss_eq,Two.Vident,sinh_two_mul,cosh_two_mul,cosh_two_mul]
  have hs:=sinh_ne_zero.mpr ha
  field_simp [hs,show cosh s^2+sinh a^2≠0 by positivity]
  nlinarith only [cosh_sq_sub_sinh_sq a,cosh_sq_sub_sinh_sq s]
lemma loss_zero (s:ℝ):loss 0 s=4*logistic (2*s):=by
  simp only [loss_eq,cosh_zero,sinh_zero,zero_pow (by decide:2≠0),one_pow,add_zero,logistic_sq,boltz,show 2*s/2=s by ring]
  field_simp [(cosh_pos _).ne'] <;> ring
lemma loss_int (a:ℝ):Integrable (loss a):=by
  by_cases h:a=0
  · subst a;simp_rw [show loss 0=(fun s:ℝ=>4*logistic (2*s)) by funext;apply loss_zero]
    exact ((integrable_comp_mul_left_iff logistic (R:=2) (by norm_num)).mpr logistic_int).const_mul _
  · have he:loss a=(fun s:ℝ=>(cosh a/sinh a)*Two.V (2*s) (2*a)):=funext (loss_V h)
    rw [he];exact ((integrable_comp_mul_left_iff (fun x=>Two.V x (2*a)) (R:=2) (by norm_num)).mpr (Double.V_int (2*a))).const_mul _
lemma logistic_mass:(∫s:ℝ,logistic s)=1:=by
  unfold logistic;simpa only [sub_zero] using integral_of_hasDerivAt_of_tendsto (fun s=>hasDerivAt_sigmoid s) logistic_int tendsto_sigmoid_atBot tendsto_sigmoid_atTop
theorem excluded_length(a:ℝ):(∫s:ℝ,loss a s)=2*length a:=by
  by_cases h:a=0
  · subst a;simp_rw [loss_zero,integral_const_mul,Measure.integral_comp_mul_left,logistic_mass];norm_num [length,smul_eq_mul]
  · simp_rw [loss_V h,integral_const_mul]
    rw [Measure.integral_comp_mul_left (fun x:ℝ=>Two.V x (2*a)) 2,smul_eq_mul,Vmass]
    norm_num [length,h];ring
end AdS4CFT3.MassGas.Edge.Virial
