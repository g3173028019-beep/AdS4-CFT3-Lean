import AdS4CFT3.ThermalPolarEquation

/-! Direct global bounds and endpoint data for derivatives of the genuine
H² spherical mean. They justify the shifted-frequency integrations by parts. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

lemma pWave_norm_bound (xi:ℝ){t:ℝ}(ht:0≤t)(θ:ℝ):‖pWave (-(horoExp xi)) t θ‖≤Real.exp (t/2):=by
  rw[pWave,posPower_norm _ (polarDen_pos t θ)]
  have E:(-(horoExp xi)).re= -(1/2:ℝ):=by simp [horoExp,Complex.mul_re]
  rw[E,show Real.exp (t/2)=Real.exp (-t)^(-(1/2):ℝ) by rw[←Real.exp_mul];congr 1;ring]
  exact Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (polarDen_lower ht θ) (by norm_num)
lemma p_norm_step (p:ℂ)(t θ:ℝ):‖pWave (p-1) t θ‖*polarDen t θ=‖pWave p t θ‖:=by
  have E:=congrArg norm (pWave_step p t θ);simpa only[norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (polarDen_pos t θ)] using E
lemma polar_E_bound (t θ:ℝ): |polarDenT t θ|≤polarDen t θ:=by
  apply (sq_le_sq₀ (abs_nonneg _) (polarDen_pos t θ).le).mp
  rw[sq_abs];nlinarith [polar_metric t θ,sq_nonneg (Real.sin θ)]
lemma pT_norm (p:ℂ)(t θ:ℝ):‖pT p t θ‖≤‖p‖*‖pWave p t θ‖:=by
  unfold pT;rw[norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,←p_norm_step p t θ,←mul_assoc]
  exact mul_le_mul_of_nonneg_left (polar_E_bound t θ) (by positivity)
lemma pTT_norm (p:ℂ)(t θ:ℝ):‖pTT p t θ‖≤(‖p*(p-1)‖+‖p‖)*‖pWave p t θ‖:=by
  unfold pTT;apply (norm_add_le _ _).trans
  have W:=p_norm_step p t θ;have V:=p_norm_step (p-1) t θ;rw[show p-1-1=p-2 by ring] at V
  simp only[norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (polarDen_pos t θ)]
  have E:=sq_le_sq₀ (abs_nonneg (polarDenT t θ)) (polarDen_pos t θ).le |>.mpr (polar_E_bound t θ)
  calc _≤ ‖p‖*‖p-1‖*‖pWave (p-2) t θ‖*polarDen t θ^2+‖p‖*‖pWave (p-1) t θ‖*polarDen t θ:=by gcongr
       _=_:=by linear_combination (‖p‖*‖p-1‖*polarDen t θ)*V+(‖p‖*‖p-1‖+‖p‖)*W
lemma angle_norm {f:ℝ→ℂ}{C:ℝ}(H:∀θ,‖f θ‖≤C):‖angleMean f‖≤C:=by
  have A:=norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Ioo (0:ℝ) Real.pi) (by simp) (fun θ _=>H θ)
  rw[Real.volume_real_Ioo_of_le Real.pi_pos.le,sub_zero] at A
  rw[angleMean,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  calc _≤Real.pi⁻¹*(C*Real.pi):=mul_le_mul_of_nonneg_left A (by positivity)
       _=C:=by field_simp
lemma growth_spherical (xi:ℝ){t:ℝ}(ht:0≤t):‖sphericalMode xi t‖≤Real.exp (t/2):=angle_norm (pWave_norm_bound xi ht)
lemma growth_sphericalT (xi:ℝ){t:ℝ}(ht:0≤t):‖sphericalT xi t‖≤‖-(horoExp xi)‖*Real.exp (t/2):=by
  apply angle_norm;intro θ;exact (pT_norm _ t θ).trans (mul_le_mul_of_nonneg_left (pWave_norm_bound xi ht θ) (norm_nonneg _))
def waveConst (xi:ℝ):ℝ:=‖(-(horoExp xi))*(-(horoExp xi)-1)‖+‖-(horoExp xi)‖
lemma waveConst_nonneg (xi:ℝ):0≤waveConst xi:=by unfold waveConst;positivity
lemma growth_sphericalTT (xi:ℝ){t:ℝ}(ht:0≤t):‖sphericalTT xi t‖≤waveConst xi*Real.exp (t/2):=by
  apply angle_norm;intro θ;exact (pTT_norm _ t θ).trans (mul_le_mul_of_nonneg_left (pWave_norm_bound xi ht θ) (waveConst_nonneg _))
lemma spherical_zero (xi:ℝ):sphericalMode xi 0=1:=by
  simp [sphericalMode,polarWave,posPower,polarDen,Measure.real,Real.pi_pos.le,Complex.real_smul,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
lemma sphericalT_zero (xi:ℝ):sphericalT xi 0=0:=by
  have F: (∫θ in Ioo (0:ℝ) Real.pi, (Real.cos θ:ℂ))=0:=by
    have I:=intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun θ:ℝ=>(Real.sin θ:ℂ)) (a:=0) (b:=Real.pi) (fun θ _=>(Real.hasDerivAt_sin θ).ofReal_comp) ((Complex.continuous_ofReal.comp Real.continuous_cos).intervalIntegrable _ _)
    rw[intervalIntegral.integral_of_le Real.pi_pos.le,integral_Ioc_eq_integral_Ioo] at I;simpa only[Real.sin_pi,Real.sin_zero,Complex.ofReal_zero,sub_self] using I
  have W(θ:ℝ):pT (-(horoExp xi)) 0 θ=(horoExp xi)*(Real.cos θ:ℂ):=by simp [pT,pWave,polarDen,polarDenT,posPower]
  simp only[sphericalT,angleMean,W,integral_const_mul,F,mul_zero]

theorem sphericalTT_meas (xi:ℝ):Measurable (sphericalTT xi):=by
  have E:deriv (sphericalT xi)=sphericalTT xi:=funext fun t=>(spherical_dtt xi t).deriv
  rw[←E];exact measurable_deriv _

#print axioms growth_sphericalTT
end
end AdS4CFT3.Scalar.Thermal
