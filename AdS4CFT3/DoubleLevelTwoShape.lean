import AdS4CFT3.DoubleRankExact
/-! # A second finite difference in the k=2 real-mass interaction
The new rank-two numerator is reduced to a difference of two shifted,
integrable sigmoid differences. -/
noncomputable section
namespace AdS4CFT3.MassGas.Double
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
def G2 (a t:ℝ):=(Two.V (t-a) a-Two.V (t+a) a)/(2*sinh a^2)
lemma G2_int (a:ℝ):Integrable (G2 a):=by
  have h:=V_int a
  have h1:=shift_int _ h (-a);have h2:=shift_int _ h a
  convert (h1.sub h2).div_const (2*sinh a^2) using 1
  funext t;change G2 a t=(Two.V (t+ -a) a-Two.V (t+a) a)/(2*sinh a^2);simp [G2,sub_eq_add_neg]
lemma pair_hyp (a t:ℝ):
    (cosh (t-a)+cosh a)*(cosh (t+a)+cosh a)=(1+cosh t)*(cosh t+cosh (2*a)):=by
  have h1:sinh t^2=cosh t^2-1:=by linarith [cosh_sq_sub_sinh_sq t]
  have h2:cosh a^2=1+sinh a^2:=by linarith [cosh_sq_sub_sinh_sq a]
  rw [cosh_add,cosh_sub,cosh_two_mul];ring_nf;rw [h1,h2];ring
lemma G2_eq {a:ℝ} (ha:a≠0) (t:ℝ):G2 a t=sinh t/((1+cosh t)*(cosh t+cosh (2*a))):=by
  have h1:0<cosh (t-a)+cosh a:=by positivity
  have h2:0<cosh (t+a)+cosh a:=by positivity
  have hs:sinh a≠0:=sinh_ne_zero.mpr ha
  have e:(cosh (t+a)+cosh a)-(cosh (t-a)+cosh a)=2*sinh t*sinh a:=by rw [cosh_add,cosh_sub];ring
  unfold G2;rw [Two.Vident,Two.Vident]
  calc _=(sinh a*((cosh (t+a)+cosh a)-(cosh (t-a)+cosh a))/
     ((cosh (t-a)+cosh a)*(cosh (t+a)+cosh a)))/(2*sinh a^2):=by field_simp [h1.ne',h2.ne',hs] <;> ring
       _=_:=by rw [pair_hyp,e];field_simp [hs] <;> ring
lemma shape2_fact {a:ℝ} (ha:a≠0) (s t:ℝ):shape 2 a s t=G2 a t*Two.V s t:=by
  have h1:2*sinh (t/2)^2=cosh t-1:=by
    have H:=cosh_two_mul (t/2);rw [show 2*(t/2)=t by ring] at H;linarith [cosh_sq_sub_sinh_sq (t/2)]
  have h2:2*(cosh (t/2)^2+sinh a^2)=cosh t+cosh (2*a):=by
    rw [cosh_two_mul];linarith [h1,cosh_sq_sub_sinh_sq a,cosh_sq_sub_sinh_sq (t/2)]
  rw [G2_eq ha,Two.Vident];simp only [shape,Nat.cast_ofNat]
  have hrat:sinh (t/2)^2/(cosh (t/2)^2+sinh a^2)=(cosh t-1)/(cosh t+cosh (2*a)):=by
    rw [←h1,←h2];field_simp [show cosh (t/2)^2+sinh a^2≠0 by positivity] <;> ring
  rw [hrat];field_simp [show cosh t+cosh (2*a)≠0 by positivity,show 1+cosh t≠0 by positivity,show cosh s+cosh t≠0 by positivity]
  linear_combination (cosh_sq_sub_sinh_sq t)
lemma shape2_dom (a s t:ℝ):0≤shape 2 a s t ∧ shape 2 a s t≤shape 1 0 s t:=by
  simp only [shape,Nat.cast_ofNat,Nat.cast_one,div_one,sinh_zero,zero_pow,add_zero]
  refine ⟨by positivity,div_le_div_of_nonneg_right ?_ (by positivity)⟩
  calc _≤sinh (t/2)^2/cosh (t/2)^2:=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [sq_nonneg (sinh a)])
       _=(sinh t/(1+cosh t))^2:=by rw [Two.half_tanh,tanh_eq_sinh_div_cosh,div_pow]
       _≤_:=by rw [div_pow];apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity);nlinarith [cosh_pos t]
lemma shape2_int (a p:ℝ):Integrable (fun z:ℝ×ℝ=>char p z.1*(shape 2 a z.1 z.2:ℂ)) (volume.prod volume):=by
  have hm:Measurable (fun z:ℝ×ℝ=>char p z.1*(shape 2 a z.1 z.2:ℂ)):=by unfold char shape;fun_prop
  apply (shape_int 0 p).norm.mono' hm.aestronglyMeasurable
  apply Eventually.of_forall;rintro ⟨s,t⟩
  change ‖char p s*(shape 2 a s t:ℂ)‖≤‖char p s*(shape 1 0 s t:ℂ)‖
  simp only [norm_mul,char_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (shape_bound 0 s t).1,abs_of_nonneg (shape2_dom a s t).1]
  exact (shape2_dom a s t).2
end AdS4CFT3.MassGas.Double
