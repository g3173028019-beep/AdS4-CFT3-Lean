import AdS4CFT3.MellinScalarTower
import AdS4CFT3.MassGasLogistic
import Mathlib.Analysis.Fourier.Inversion

/-! # Gamma-pair Fourier transform for the Barnes normalization
The logistic change of variables makes the real a>0 strip explicit. Used
for the Mellin inversion of the physical stress-bottom pole, not assumed
as an unverified Barnes identity. -/
namespace AdS4CFT3.BarnesProfile
open Real MeasureTheory Set Filter FourierTransform Oscillatory MassGas
open scoped Topology FourierTransform ComplexConjugate
noncomputable section

def f (a x:ℝ) := (logistic x)^a
def fC (a x:ℝ) : ℂ:=f a x
def z (a t:ℝ):ℂ:=(a:ℂ)+(t:ℂ)*Complex.I
def pair (a t:ℝ) :ℂ:=Complex.Gamma (z a t)*Complex.Gamma (conj (z a t))/(Gamma (2*a):ℂ)

theorem pull (a t x:ℝ) :
    let y:=sigmoid x
    (y*(1-y)) • ((y:ℂ)^(z a t-1)*(1-(y:ℂ))^(conj (z a t)-1))=fC a x*char t x :=by
  let y:=sigmoid x;let w:=1-y
  have hy:0<y:=sigmoid_pos _;have hw:0<w:=sub_pos.mpr (sigmoid_lt_one _)
  have hrel:y*exp (-x)=w:=(sigmoid_mul_rexp_neg x).trans (sigmoid_neg x)
  have hl:log y=log w+x:=by have h:=congrArg log hrel;rw [log_mul hy.ne' (exp_pos _).ne',log_exp] at h;linarith
  have hj : ((y*w:ℝ):ℂ)=Complex.exp ((log y:ℂ)+(log w:ℂ)) :=by rw [Complex.exp_add,←Complex.ofReal_exp,←Complex.ofReal_exp,exp_log hy,exp_log hw];push_cast;rfl
  have hf : fC a x=Complex.exp ((a:ℂ)*((log y:ℂ)+(log w:ℂ))) :=by
    change (((y*w)^a:ℝ):ℂ)=_
    rw [Real.rpow_def_of_pos (mul_pos hy hw),log_mul hy.ne' hw.ne',Complex.ofReal_exp];push_cast;ring_nf
  dsimp only
  change (y*w) • ((y:ℂ)^(z a t-1)*(1-(y:ℂ))^(conj (z a t)-1))=_
  rw [Complex.real_smul,hj,show 1-(y:ℂ)=(w:ℂ) by dsimp only [w];push_cast;rfl,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'),
    ←Complex.ofReal_log hy.le,←Complex.ofReal_log hw.le,hf,char,←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
  congr 1;rw [hl];simp [z,Complex.conj_ofReal,Complex.conj_I];push_cast;ring

theorem fourier_pair {a:ℝ} (ha:0<a) (t:ℝ) : (∫x:ℝ,fC a x*char t x)=pair a t :=by
  let g (y:ℝ) := (y:ℂ)^(z a t-1)*(1-(y:ℂ))^(conj (z a t)-1)
  have hsubst:=integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=Set.univ)
    MeasurableSet.univ (fun x _=>(hasDerivAt_sigmoid x).hasDerivWithinAt)
    (sigmoid_strictMono.monotone.monotoneOn Set.univ) g
  rw [Set.image_univ,range_sigmoid,setIntegral_univ] at hsubst
  have hbeta:(∫x:ℝ,fC a x*char t x)=Complex.betaIntegral (z a t) (conj (z a t)) :=by
    unfold Complex.betaIntegral;rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    calc _=∫x:ℝ,(sigmoid x*(1-sigmoid x)) • g (sigmoid x):=integral_congr_ae (.of_forall fun x=>(pull a t x).symm)
         _=_:=hsubst.symm
  have hz:0<(z a t).re:=by simpa [z,Complex.add_re,Complex.mul_re] using ha
  have hsum:z a t+conj (z a t)=((2*a:ℝ):ℂ):=by simp [z];push_cast;ring
  rw [hbeta,Complex.betaIntegral_eq_Gamma_mul_div _ _ hz (by simpa using hz),hsum,Complex.Gamma_ofReal,pair]

theorem f_pos (a x:ℝ) : 0<f a x:=Real.rpow_pos_of_pos (logistic_pos _) _
theorem continuous_f (a:ℝ) : Continuous (f a):=continuous_logistic.rpow_const (fun x=>Or.inl (logistic_pos x).ne')
theorem mass {a:ℝ} (ha:0<a) : (∫x:ℝ,f a x)=(Gamma a)^2/Gamma (2*a) :=by
  have h:=fourier_pair ha 0
  simp only [fC,char,zero_mul,Complex.ofReal_zero,Complex.exp_zero,mul_one,pair,z,zero_add,
    add_zero,Complex.conj_ofReal,Complex.Gamma_ofReal,integral_complex_ofReal,←sq] at h
  exact_mod_cast h

theorem integrable_f {a:ℝ} (ha:0<a) : Integrable (f a) :=
  Integrable.of_integral_ne_zero ((mass ha).trans_ne (div_pos (sq_pos_of_pos (Gamma_pos_of_pos ha)) (Gamma_pos_of_pos (by positivity))).ne')

theorem pair_norm {a:ℝ} (ha:0<a) (t:ℝ) : ‖pair a t‖=‖Complex.Gamma (z a t)‖^2/Gamma (2*a) :=by
  rw [pair,Complex.Gamma_conj,norm_div,norm_mul,Complex.norm_conj,Complex.norm_real,
    Real.norm_of_nonneg (Gamma_pos_of_pos (by positivity)).le,sq]

theorem gamma_bound {a:ℝ} (ha:0<a) (t:ℝ) : ‖Complex.Gamma (z a t)‖^2≤(Gamma a)^2 :=by
  have H:=norm_integral_le_integral_norm (μ:=volume) (fun x:ℝ=>fC a x*char t x)
  rw [fourier_pair ha,pair_norm ha] at H
  simp only [norm_mul,char_norm,mul_one,fC,Complex.norm_real,
    Real.norm_of_nonneg (f_pos _ _).le,mass ha] at H
  exact (div_le_div_iff_of_pos_right (Gamma_pos_of_pos (by positivity))).mp H

theorem square (a t:ℝ) : ‖z a t‖^2=a^2+t^2 := by rw [Complex.sq_norm];simp [z,Complex.normSq_apply];ring

theorem gamma_decay {a:ℝ} (ha:0<a) (t:ℝ) :
    ‖Complex.Gamma (z a t)‖^2 ≤ (Gamma (a+1))^2/(a^2+t^2) :=by
  have h:=gamma_bound (show 0<a+1 by linarith) t
  have hne:z a t≠0:=by intro e;have h:=congrArg Complex.re e;simp [z,Complex.add_re,Complex.mul_re] at h;linarith
  rw [show z (a+1) t=z a t+1 by unfold z;push_cast;ring,Complex.Gamma_add_one _ hne,norm_mul,mul_pow,square] at h
  exact (le_div_iff₀ (by positivity)).mpr ((mul_comm _ _).trans_le h)

#print axioms fourier_pair
#print axioms gamma_decay
end
end AdS4CFT3.BarnesProfile
