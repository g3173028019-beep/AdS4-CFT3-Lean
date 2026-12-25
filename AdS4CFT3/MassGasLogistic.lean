import AdS4CFT3.MassGasProbability

/-! # Fourier transform of the logistic density
The change of variable y=σ(x) turns the exact transform into an Euler
beta integral. Together with the existing sech transform, this supplies
the analytic factors of the interacting two-eigenvalue partition. -/
noncomputable section
namespace AdS4CFT3.MassGas
open Oscillatory QuantumGas Real MeasureTheory Filter Set
open scoped Topology

def logistic (x : ℝ) := sigmoid x*(1-sigmoid x)

lemma logistic_sq (x : ℝ) : logistic x=boltz x^2 := by
  rw [logistic,←sigmoid_neg,sigmoid_def,sigmoid_def,neg_neg,boltz,cosh_eq,exp_neg,
    show exp x=exp (x/2)^2 by rw [sq,←exp_add];congr 1;ring,
    exp_neg]
  have hp := exp_pos (x/2)
  field_simp;ring

lemma logistic_pos (x:ℝ) : 0<logistic x := mul_pos (sigmoid_pos _) (sub_pos.mpr (sigmoid_lt_one _))
lemma logistic_le (x:ℝ) : logistic x≤1 := by
  unfold logistic
  have hs := sigmoid_pos x; have ht:=sigmoid_lt_one x
  nlinarith [sq_nonneg (sigmoid x)]
lemma continuous_logistic : Continuous logistic := continuous_sigmoid.mul (continuous_const.sub continuous_sigmoid)
lemma logistic_int : Integrable logistic := by
  apply boltz_integrable.mono' continuous_logistic.aestronglyMeasurable
  apply Eventually.of_forall;intro x
  rw [Real.norm_eq_abs,abs_of_pos (logistic_pos _),logistic_sq]
  have h : |boltz x|≤1 := by simpa using boltz_bound x
  have hp : 0<boltz x := by unfold boltz;positivity
  rw [abs_of_pos hp] at h; nlinarith

private lemma logistic_pullback (p x : ℝ) :
    let y:=sigmoid x
    (y*(1-y)) • (((y:ℂ)^((1+(p:ℂ)*Complex.I)-1)) *
      (1-(y:ℂ))^((1-(p:ℂ)*Complex.I)-1)) = (logistic x:ℂ)*char p x := by
  let y:=sigmoid x
  let w:=1-y
  have hy : 0<y:=sigmoid_pos _
  have hw : 0<w:=sub_pos.mpr (sigmoid_lt_one x)
  have hrel : y*exp (-x)=w := (sigmoid_mul_rexp_neg x).trans (sigmoid_neg x)
  have hlog : log y=log w+x := by
    have h:=congrArg log hrel;rw [log_mul hy.ne' (exp_pos _).ne',log_exp] at h;linarith
  dsimp only
  change (y*w) • ((y:ℂ)^_*(1-(y:ℂ))^_)=(logistic x:ℂ)*_
  rw [Complex.real_smul,show 1-(y:ℂ)=(w:ℂ) by dsimp only [w];push_cast;rfl,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hw.ne'),
      ←Complex.ofReal_log hy.le,←Complex.ofReal_log hw.le,←Complex.exp_add,char]
  congr 2
  rw [hlog];push_cast;ring

/-- Valid also at p=0, before introducing the removable singularity. -/
theorem logistic_gamma (p:ℝ) : (∫x:ℝ,(logistic x:ℂ)*char p x)=
    Complex.Gamma (1+(p:ℂ)*Complex.I)*Complex.Gamma (1-(p:ℂ)*Complex.I) := by
  let s:ℂ:=1+(p:ℂ)*Complex.I
  let t:ℂ:=1-(p:ℂ)*Complex.I
  let g (y:ℝ) := (y:ℂ)^(s-1)*(1-(y:ℂ))^(t-1)
  have hsubst := integral_image_eq_integral_deriv_smul_of_monotoneOn (s:=Set.univ)
    MeasurableSet.univ (fun x _=>(hasDerivAt_sigmoid x).hasDerivWithinAt)
    (sigmoid_strictMono.monotone.monotoneOn Set.univ) g
  rw [Set.image_univ,range_sigmoid,setIntegral_univ] at hsubst
  have hbeta : (∫x:ℝ,(logistic x:ℂ)*char p x)=Complex.betaIntegral s t := by
    unfold Complex.betaIntegral;rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
    calc _ = ∫x:ℝ,(sigmoid x*(1-sigmoid x)) • g (sigmoid x) :=
              integral_congr_ae (.of_forall fun x=>(logistic_pullback p x).symm)
         _ = _ := hsubst.symm
  have hs : 0<s.re := by norm_num [s,Complex.add_re,Complex.mul_re]
  have ht : 0<t.re := by norm_num [t,Complex.sub_re,Complex.mul_re]
  have hg := Complex.Gamma_mul_Gamma_eq_betaIntegral hs ht
  have hg2 : Complex.Gamma 2=1 := by simpa using Complex.Gamma_nat_eq_factorial 1
  rw [show s+t=2 by dsimp only [s,t];ring,hg2,one_mul] at hg
  exact hbeta.trans hg.symm

theorem logistic_transform {p:ℝ} (hp:p≠0) :
    (∫x:ℝ,(logistic x:ℂ)*char p x)=((π*p/sinh (π*p):ℝ):ℂ) := by
  let z:ℂ := (p:ℂ)*Complex.I
  have hz : z≠0 := mul_ne_zero (by exact_mod_cast hp) Complex.I_ne_zero
  have he := Complex.Gamma_mul_Gamma_one_sub z
  have heq : Complex.sin ((π:ℂ)*z) = (sinh (π*p):ℂ)*Complex.I := by
    rw [show (π:ℂ)*z=((π*p:ℝ):ℂ)*Complex.I by dsimp [z];push_cast;ring,
      Complex.sin_mul_I,Complex.ofReal_sinh]
  rw [heq] at he
  rw [logistic_gamma,show 1+(p:ℂ)*Complex.I=z+1 by ring,Complex.Gamma_add_one z hz,mul_assoc,he]
  dsimp [z];push_cast;field_simp [Complex.I_ne_zero]

theorem logistic_transform_zero : (∫x:ℝ,(logistic x:ℂ)*char 0 x)=1 := by
  simp [logistic_gamma,Complex.Gamma_one]

end AdS4CFT3.MassGas
