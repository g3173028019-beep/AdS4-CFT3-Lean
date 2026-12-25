import AdS4CFT3.DoubleRankChart
/-! # Two-body Fourier identities with both real sources active
Integration by parts applies to the decaying difference of sigmoids, not
to either nonintegrable sigmoid separately. -/
noncomputable section
namespace AdS4CFT3.MassGas.Double
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def FT (f:ℝ→ℝ) (p:ℝ):ℂ:=∫x:ℝ,char p x*(f x:ℂ)
lemma shift_int (f:ℝ→ℝ) (hf:Integrable f) (b:ℝ):Integrable (fun x:ℝ=>f (x+b)):=by
  simpa [Function.comp_def] using (measurePreserving_add_right (volume:Measure ℝ) b).integrable_comp_of_integrable hf
lemma charint {f:ℝ→ℝ} (hf:Integrable f) (p:ℝ):Integrable (fun x:ℝ=>char p x*(f x:ℂ)):=by
  have h:Integrable (fun x:ℝ=>(f x:ℂ)):=Complex.ofRealCLM.integrable_comp hf
  apply h.norm.mono' ((char_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul h.aestronglyMeasurable)
  exact .of_forall fun x=>by simp [char_norm]
lemma shiftFT (f:ℝ→ℝ) (p b:ℝ):
    (∫x:ℝ,char p x*(f (x+b):ℂ))=char p (-b)*FT f p:=by
  have H(x:ℝ):char p x=char p (-b)*char p (x+b):=by unfold char;rw [←Complex.exp_add];congr 1;push_cast;ring
  have he(x:ℝ):char p x*(f (x+b):ℂ)=char p (-b)*(char p (x+b)*(f (x+b):ℂ)):=by nth_rw 1 [H x];ring
  simp_rw [he,integral_const_mul]
  rw [integral_add_right_eq_self (fun x:ℝ=>char p x*(f x:ℂ)) b];rfl
lemma charD (p x:ℝ):HasDerivAt (char p) (((p:ℂ)*Complex.I)*char p x) x:=by
  have H:=((((hasDerivAt_id' x).const_mul p).ofReal_comp.mul_const Complex.I).cexp)
  apply H.congr_deriv;unfold char;try dsimp
  push_cast;ring
lemma V_int (t:ℝ):Integrable (fun x=>Two.V x t):=by
  have h:=Two.Hint (a:=cosh t) (cosh_pos _).le
  have e(x:ℝ):Two.V x t=sinh t*Two.H (cosh t) x:=by rw [Two.Vident,Two.H,add_comm (cosh t)];ring
  simp_rw [e];exact h.const_mul _
lemma V_der (t s:ℝ):HasDerivAt (fun x:ℝ=>(Two.V x t:ℂ)) (((logistic (s+t)-logistic (s-t):ℝ):ℂ)) s:=by
  apply HasDerivAt.ofReal_comp
  apply (((hasDerivAt_sigmoid (s+t)).comp s ((hasDerivAt_id' s).add_const t)).sub
      ((hasDerivAt_sigmoid (s-t)).comp s ((hasDerivAt_id' s).sub_const t))).congr_deriv
  dsimp [logistic];ring
lemma V_transform (t p:ℝ):((p:ℂ)*Complex.I)*FT (fun x=>Two.V x t) p=
    (char p t-char p (-t))*FT logistic p:=by
  have hA:=charint (shift_int logistic logistic_int t) p
  have hB:=charint (shift_int logistic logistic_int (-t)) p
  have hv:=charint (V_int t) p
  let c:=(p:ℂ)*Complex.I
  have h1:Integrable (fun x:ℝ=>char p x*((logistic (x+t)-logistic (x-t):ℝ):ℂ)):=by
    have hB':Integrable (fun x:ℝ=>char p x*(logistic (x-t):ℂ)):=by simpa only [sub_eq_add_neg] using hB
    convert hA.sub hB' using 1;funext x;change _=char p x*(logistic (x+t):ℂ)-char p x*(logistic (x-t):ℂ);push_cast;ring
  have h2:Integrable (fun x:ℝ=>(c*char p x)*(Two.V x t:ℂ)):=by
    simpa [mul_assoc] using hv.const_mul c
  have H:=integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _=>charD p x) (fun x _=>V_der t x) h1 h2 hv
  have hb:Integrable (fun x:ℝ=>char p x*(logistic (x-t):ℂ)):=by simpa [sub_eq_add_neg] using hB
  simp only [Complex.ofReal_sub,mul_sub,mul_assoc] at H
  rw [integral_sub hA hb,integral_const_mul,shiftFT,show (fun x:ℝ=>char p x*(logistic (x-t):ℂ))=
        (fun x=>char p x*(logistic (x+ -t):ℂ)) by simp [sub_eq_add_neg],shiftFT,neg_neg] at H
  rw [integral_const_mul] at H
  change _=-((p:ℂ)*(Complex.I*FT (fun x=>Two.V x t) p)) at H
  linear_combination H
def G (a t:ℝ):=sinh t/(cosh t^2+sinh a^2)
lemma G_shift {a:ℝ} (ha:a≠0) (t:ℝ):
    G a t=(Two.H 0 (t-a)-Two.H 0 (t+a))/(2*sinh a):=by
  have hs:sinh a≠0:=sinh_ne_zero.mpr ha
  have he:cosh (t+a)*cosh (t-a)=cosh t^2+sinh a^2:=by
    rw [cosh_add,cosh_sub];linear_combination cosh t^2*cosh_sq_sub_sinh_sq a+sinh a^2*cosh_sq_sub_sinh_sq t
  unfold G Two.H;simp only [zero_add];rw [←he];field_simp [hs,(cosh_pos _).ne'];rw [cosh_add,cosh_sub];ring
lemma G_int {a:ℝ} (ha:a≠0):Integrable (G a):=by
  have h:=Two.Hint (a:=0) (by norm_num)
  have hm:=shift_int _ h (-a);have hp:=shift_int _ h a
  simp_rw [show G a=(fun t=>(Two.H 0 (t+ -a)-Two.H 0 (t+a))/(2*sinh a)) by funext t;rw [G_shift ha,sub_eq_add_neg t a]]
  exact (hm.sub hp).div_const _
lemma G_transform {a:ℝ} (ha:a≠0) (p:ℝ):FT (G a) p=
    (char p a-char p (-a))/(2*(sinh a:ℝ))*((π/cosh (π*p/2):ℝ):ℂ):=by
  have h:=Two.Hint (a:=0) (by norm_num)
  have hm:=charint (shift_int _ h (-a)) p;have hp:=charint (shift_int _ h a) p
  have h0:FT (Two.H 0) p=((π/cosh (π*p/2):ℝ):ℂ):=by unfold FT;simp_rw [mul_comm (char p _)];exact Two.H0_transform p
  unfold FT
  have hh(t:ℝ):char p t*(G a t:ℂ)=
      (char p t*(Two.H 0 (t+ -a):ℂ)-char p t*(Two.H 0 (t+a):ℂ))/(2*(sinh a:ℝ)):=by
    rw [G_shift ha,sub_eq_add_neg t a];push_cast;ring
  simp_rw [hh,integral_div,integral_sub hm hp,shiftFT,neg_neg,h0];ring
lemma char_sine (p t:ℝ):char p t-char p (-t)=2*(sin (p*t):ℂ)*Complex.I:=by
  unfold char;rw [Complex.exp_mul_I,Complex.exp_mul_I,mul_neg,Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,←Complex.ofReal_sin];ring
end AdS4CFT3.MassGas.Double
