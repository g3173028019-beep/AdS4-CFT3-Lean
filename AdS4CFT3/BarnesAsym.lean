import AdS4CFT3.BarnesIntegral
/-! # Asymmetric Barnes density for the crossed unprotected exchange
The two real logistic exponents are independent. This is needed because a
single symmetric t contour for both crossed diagrams pinches at t=u=1. -/
namespace AdS4CFT3.BarnesAsym
open Real MeasureTheory Set Filter FourierTransform Oscillatory MassGas BarnesProfile
open scoped Topology FourierTransform RealInnerProductSpace ComplexConjugate
noncomputable section

def h (a c x:ℝ):=(sigmoid x)^a*(1-sigmoid x)^c
def hc (a c x:ℝ):ℂ:=h a c x
def G (a x:ℝ):=Complex.Gamma (z a x)
def qp (a c t:ℝ):=G a t*G c (-t)/(Gamma (a+c):ℂ)
theorem gp (a t:ℝ):G a (-t)=conj (G a t):=by rw [G,G,show z a (-t)=conj (z a t) by simp [z],Complex.Gamma_conj]
theorem pull (a c t x:ℝ) :
    let y:=sigmoid x
    (y*(1-y)) • ((y:ℂ)^(z a t-1)*(1-(y:ℂ))^(z c (-t)-1))=hc a c x*char t x :=by
  let y:=sigmoid x;let w:=1-y
  have hy:0<y:=sigmoid_pos _;have hw:0<w:=sub_pos.mpr (sigmoid_lt_one _)
  have hrel:y*exp (-x)=w:=(sigmoid_mul_rexp_neg x).trans (sigmoid_neg x)
  have hl:log y=log w+x:=by have H:=congrArg log hrel;rw [log_mul hy.ne' (exp_pos _).ne',log_exp] at H;linarith
  have hj : ((y*w:ℝ):ℂ)=Complex.exp ((log y:ℂ)+(log w:ℂ)) :=by rw [Complex.exp_add,←Complex.ofReal_exp,←Complex.ofReal_exp,exp_log hy,exp_log hw];push_cast;rfl
  have hf : hc a c x=Complex.exp ((a:ℂ)*(log y:ℂ)+(c:ℂ)*(log w:ℂ)) :=by
    change ((y^a*w^c:ℝ):ℂ)=_
    rw [Real.rpow_def_of_pos hy,Real.rpow_def_of_pos hw,←exp_add,Complex.ofReal_exp];push_cast;ring_nf
  dsimp only
  change (y*w) • ((y:ℂ)^(z a t-1)*(1-(y:ℂ))^(z c (-t)-1))=_
  rw [Complex.real_smul,hj,show 1-(y:ℂ)=(w:ℂ) by dsimp only [w];push_cast;rfl,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'),
    ←Complex.ofReal_log hy.le,←Complex.ofReal_log hw.le,hf,char,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1;rw [hl];simp [z];push_cast;ring

theorem fourier_pair {a c:ℝ} (ha:0<a) (hc':0<c) (t:ℝ) : (∫x:ℝ,hc a c x*char t x)=qp a c t :=by
  let g (y:ℝ) := (y:ℂ)^(z a t-1)*(1-(y:ℂ))^(z c (-t)-1)
  have H:=integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=Set.univ)
    MeasurableSet.univ (fun x _=>(hasDerivAt_sigmoid x).hasDerivWithinAt)
    (sigmoid_strictMono.monotone.monotoneOn Set.univ) g
  rw [Set.image_univ,range_sigmoid,setIntegral_univ] at H
  have hbeta:(∫x:ℝ,hc a c x*char t x)=Complex.betaIntegral (z a t) (z c (-t)) :=by
    unfold Complex.betaIntegral;rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    calc _=∫x:ℝ,(sigmoid x*(1-sigmoid x)) • g (sigmoid x):=integral_congr_ae (.of_forall fun x=>(pull a c t x).symm)
         _=_:=H.symm
  have hsum:z a t+z c (-t)=((a+c:ℝ):ℂ):=by simp [z];push_cast;ring
  have hz (a t:ℝ):(z a t).re=a:=by simp [z,Complex.add_re,Complex.mul_re]
  rw [hbeta,Complex.betaIntegral_eq_Gamma_mul_div _ _ (by rwa [hz]) (by rwa [hz]),hsum,Complex.Gamma_ofReal,qp,G,G]

theorem mass {a c:ℝ} (ha:0<a) (hc':0<c) : (∫x:ℝ,h a c x)=Gamma a*Gamma c/Gamma (a+c) :=by
  have H:=fourier_pair ha hc' 0
  simp only [hc,char,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,qp,z,G,
    neg_zero,zero_add,add_zero,Complex.Gamma_ofReal,integral_complex_ofReal] at H
  exact_mod_cast H
theorem h_int {a c:ℝ} (ha:0<a) (hc':0<c) :Integrable (h a c) :=
  Integrable.of_integral_ne_zero ((mass ha hc').trans_ne (div_pos (mul_pos (Gamma_pos_of_pos ha) (Gamma_pos_of_pos hc')) (Gamma_pos_of_pos (by positivity))).ne')
theorem hci {a c:ℝ} (ha:0<a) (hc':0<c):Integrable (hc a c):=(h_int ha hc').ofReal
theorem hcc (a c:ℝ):Continuous (hc a c):=by
  apply Complex.continuous_ofReal.comp
  exact (continuous_sigmoid.rpow_const (fun x=>Or.inl (sigmoid_pos x).ne')).mul
    ((continuous_const.sub continuous_sigmoid).rpow_const (fun x=>Or.inl (sub_pos.mpr (sigmoid_lt_one x)).ne'))
theorem transform {a c:ℝ} (ha:0<a) (hc':0<c) (ξ:ℝ):𝓕 (hc a c) ξ=qp a c (-2*π*ξ) :=by
  rw [Real.fourier_eq',←fourier_pair ha hc']
  apply integral_congr_ae (.of_forall ?_);intro x
  rw [smul_eq_mul,mul_comm,char];congr 3;rw [Real.inner_apply];ring
theorem gsq {a:ℝ} (ha:0<a):Integrable (fun ξ:ℝ=>‖G a (-2*π*ξ)‖^2) :=by
  apply ((BarnesIntegral.int_ft ha).norm.const_mul (Gamma (2*a))).congr
  apply Eventually.of_forall;intro ξ
  change Gamma (2*a)*‖𝓕 (fC a) ξ‖=‖G a (-2*π*ξ)‖^2
  rw [BarnesIntegral.transform ha,pair_norm ha]
  change Gamma (2*a)*(‖G a (-2*π*ξ)‖^2/Gamma (2*a))=_
  field_simp [(Gamma_pos_of_pos (show 0<2*a by positivity)).ne']

theorem fti {a c:ℝ} (ha:0<a) (hc':0<c) : Integrable (𝓕 (hc a c)) :=by
  have hG:0<Gamma (a+c):=Gamma_pos_of_pos (by positivity)
  have cc:Continuous (𝓕 (hc a c)):=VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ (hci ha hc')
  apply (((gsq ha).add (gsq hc')).div_const (2*Gamma (a+c))).mono' cc.aestronglyMeasurable
  apply Eventually.of_forall;intro ξ
  rw [transform ha hc',qp,gp,norm_div,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg hG.le]
  change _≤(‖G a (-2*π*ξ)‖^2+‖G c (-2*π*ξ)‖^2)/(2*Gamma (a+c))
  field_simp [hG];nlinarith [sq_nonneg (‖G a (-(2*π*ξ))‖-‖G c (-(2*π*ξ))‖)]

theorem flip (a c x:ℝ):hc a c (-x)=hc c a x:=by
  unfold hc h;rw [sigmoid_neg];simp only [sub_sub_cancel];ring
theorem double {a c:ℝ}(ha:0<a)(hc':0<c)(x:ℝ):𝓕 (𝓕 (hc a c)) x=hc c a x :=by
  have H:=congrFun ((hcc a c).fourierInv_fourier_eq (hci ha hc') (fti ha hc')) (-x)
  rw [Real.fourierInv_eq_fourier_neg,neg_neg,flip] at H;exact H
#print axioms fourier_pair
#print axioms fti
end
end AdS4CFT3.BarnesAsym
