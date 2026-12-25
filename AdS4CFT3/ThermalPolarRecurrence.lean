import AdS4CFT3.ThermalPolarBounds

/-! A frequency-shift recurrence obtained from the honest H² spherical
ODE. The temporal endpoint is essential and supplies the finite contact. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

def sphericalK (xi t:ℝ):ℂ:=sphericalT xi t/(Real.sinh t:ℂ)
lemma spherical_recur (xi:ℝ){t:ℝ}(ht:0<t):
    (Real.exp t:ℂ)*sphericalK xi t=sphericalT xi t-sphericalTT xi t-(angularSpec xi:ℂ)*sphericalMode xi t:=by
  have S: (Real.sinh t:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr ht).ne'
  rw[←Real.cosh_add_sinh,Complex.ofReal_add,sphericalK];field_simp[S]
  apply mul_left_cancel₀ S;linear_combination spherical_equation xi t
lemma boost_shift (ω:ℂ)(t:ℝ):boostPhase (ω+I) t=boostPhase ω t*(Real.exp (-t):ℂ):=by
  rw[boostPhase,boostPhase,Complex.ofReal_exp,←Complex.exp_add,Complex.ofReal_neg];congr 1;linear_combination (t:ℂ)*Complex.I_sq
lemma shifted_decay {ω:ℂ}(hω:0≤ω.im){f:ℝ→ℂ}{C:ℝ}(H:∀t,0≤t→‖f t‖≤C*Real.exp (t/2)){t:ℝ}(ht:0≤t):
    ‖boostPhase (ω+I) t*f t‖≤C*Real.exp (-(1/2:ℝ)*t):=by
  rw[boost_shift,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  calc _≤(1*Real.exp (-t))*(C*Real.exp (t/2)):=mul_le_mul (mul_le_mul_of_nonneg_right (boost_norm hω ht) (Real.exp_pos _).le) (H t ht) (norm_nonneg _) (by positivity)
       _=C*Real.exp (-(1/2:ℝ)*t):=by rw[one_mul,mul_left_comm,←Real.exp_add];congr 2;ring
lemma shifted_int {ω:ℂ}(hω:0≤ω.im){f:ℝ→ℂ}{C:ℝ}(M:Measurable f)(H:∀t,0≤t→‖f t‖≤C*Real.exp (t/2)):
    IntegrableOn (fun t=>boostPhase (ω+I) t*f t) (Ioi 0):=by
  have M':Measurable (fun t=>boostPhase (ω+I) t*f t):=(continuous_iff_continuousAt.mpr fun t=>(boost_deriv (ω+I) t).continuousAt).measurable.mul M
  apply ((integrableOn_exp_mul_Ioi (show -(1/2:ℝ)<0 by norm_num) 0).const_mul C).mono' M'.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using shifted_decay hω H (le_of_lt ht)
lemma shifted_zero {ω:ℂ}(hω:0≤ω.im){f:ℝ→ℂ}{C:ℝ}(H:∀t,0≤t→‖f t‖≤C*Real.exp (t/2)):
    Tendsto (fun t=>boostPhase (ω+I) t*f t) atTop (𝓝 0):=by
  have A:Tendsto (fun t:ℝ=> -(1/2:ℝ)*t) atTop atBot:=Tendsto.const_mul_atTop_of_neg (show -(1/2:ℝ)<0 by norm_num) tendsto_id
  have L:Tendsto (fun t:ℝ=>Real.exp (-(1/2:ℝ)*t)) atTop (𝓝 0):=Real.tendsto_exp_atBot.comp A
  have K:Tendsto (fun t:ℝ=>C*Real.exp (-(1/2:ℝ)*t)) atTop (𝓝 0):=by simpa only[mul_zero] using L.const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr;apply squeeze_zero' (Eventually.of_forall fun t=>norm_nonneg (boostPhase (ω+I) t*f t)) _ K
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using shifted_decay hω H ht
lemma shifted_ibp {ω:ℂ}(hω:0≤ω.im){f g:ℝ→ℂ}{C B:ℝ}(D:∀t,HasDerivAt f (g t) t)(M:Measurable g)
    (F:∀t,0≤t→‖f t‖≤C*Real.exp (t/2))(G:∀t,0≤t→‖g t‖≤B*Real.exp (t/2)):
    (∫t in Ioi (0:ℝ),boostPhase (ω+I) t*g t)= -f 0-I*(ω+I)*(∫t in Ioi (0:ℝ),boostPhase (ω+I) t*f t):=by
  have FI:=shifted_int hω (continuous_iff_continuousAt.mpr fun t=>(D t).continuousAt).measurable F
  have GI:=shifted_int hω M G
  have J(t:ℝ):HasDerivAt (fun x=>boostPhase (ω+I) x*f x) (I*(ω+I)*(boostPhase (ω+I) t*f t)+boostPhase (ω+I) t*g t) t:=by apply ((boost_deriv (ω+I) t).mul (D t)).congr_deriv;ring
  have H:=integral_Ioi_of_hasDerivAt_of_tendsto' (a:=0) (fun t _=>J t) ((FI.const_mul _).add GI) (shifted_zero hω F)
  rw[integral_add (FI.const_mul _) GI,integral_const_mul,boost_zero,one_mul,zero_sub] at H;linear_combination H

theorem polar_response_recurrence {ω:ℂ}(hω:0≤ω.im)(xi:ℝ):
    (∫t in Ioi (0:ℝ),boostPhase ω t*sphericalK xi t)+I*ω=
    (ω^2+I*ω-(angularSpec xi:ℂ))*(∫t in Ioi (0:ℝ),boostPhase (ω+I) t*sphericalMode xi t):=by
  have F:∀t,0≤t→‖sphericalMode xi t‖≤1*Real.exp (t/2):=fun t ht=>by simpa using growth_spherical xi ht
  have G:∀t,0≤t→‖sphericalT xi t‖≤‖-(horoExp xi)‖*Real.exp (t/2):=fun _ ht=>growth_sphericalT xi ht
  have D:∀t,0≤t→‖sphericalTT xi t‖≤waveConst xi*Real.exp (t/2):=fun _ ht=>growth_sphericalTT xi ht
  have FM:Measurable (sphericalMode xi):=(continuous_iff_continuousAt.mpr fun t=>(spherical_dt xi t).continuousAt).measurable
  have GM:Measurable (sphericalT xi):=(continuous_iff_continuousAt.mpr fun t=>(spherical_dtt xi t).continuousAt).measurable
  have FI:=shifted_int hω FM F;have GI:=shifted_int hω GM G;have DI:=shifted_int hω (sphericalTT_meas xi) D
  have H0:=shifted_ibp hω (spherical_dt xi) GM F G;have H1:=shifted_ibp hω (spherical_dtt xi) (sphericalTT_meas xi) G D
  rw[spherical_zero] at H0;rw[sphericalT_zero,neg_zero,zero_sub] at H1
  let z:=ω+I
  have E(t:ℝ)(ht:0<t):boostPhase ω t*sphericalK xi t=boostPhase z t*sphericalT xi t-boostPhase z t*sphericalTT xi t-(angularSpec xi:ℂ)*(boostPhase z t*sphericalMode xi t):=by
    calc _=boostPhase z t*((Real.exp t:ℂ)*sphericalK xi t):=by unfold z;rw[boost_shift,Real.exp_neg,Complex.ofReal_inv];field_simp[Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero t)]
         _=_:=by rw[spherical_recur xi ht];ring
  have W:IntegrableOn (fun t=>boostPhase z t*sphericalT xi t-boostPhase z t*sphericalTT xi t) (Ioi 0):=GI.sub DI
  rw[setIntegral_congr_fun (s:=Ioi (0:ℝ)) measurableSet_Ioi (fun t ht=>E t ht),integral_sub W (FI.const_mul _),integral_sub GI DI,integral_const_mul]
  rw[H1,H0];linear_combination -(1+(ω+I)^2*(∫t in Ioi (0:ℝ),boostPhase (ω+I) t*sphericalMode xi t))*Complex.I_sq

#print axioms polar_response_recurrence
end
end AdS4CFT3.Scalar.Thermal
