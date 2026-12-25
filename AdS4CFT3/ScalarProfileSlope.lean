import AdS4CFT3.ScalarPacketFields

/-! Uniform single-mode slope and legitimate radial differentiation of the
unsubtracted extension for every L¹ Fourier source at fixed positive depth. -/
namespace AdS4CFT3.Scalar
open AdS4CFT3.CFT Real MeasureTheory Set Filter Polynomial
open scoped Topology
noncomputable section

private def wt0 (a t:ℝ):=t^(a-1)*exp (-t)
private def wtB (a b t:ℝ):=wt0 a t*exp (-b/t)
private def wtD (a b t:ℝ):= -(wtB a b t/t)

private theorem mass0 {a:ℝ}(ha:0<a) : (∫t:ℝ in Ioi 0,wt0 a t)=Gamma a := by rw [Gamma_eq_integral ha];simp[wt0,mul_comm]
private theorem wt0pos (a:ℝ){t:ℝ}(ht:0<t):0≤wt0 a t := mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le
private theorem wtBslope {a u t:ℝ}(hu:0<u)(ht:0<t) : |wtD a u t|≤wt0 a t/u := by
  have h := (mul_exp_neg_le_exp_neg_one (u/t)).trans (by norm_num : exp (-1:ℝ)≤1)
  have hu' : exp (-u/t)/t≤1/u := by
    rw [div_le_div_iff₀ ht hu];have H := (div_le_iff₀ ht).mp (show exp (-u/t)*u/t≤1 by rw [neg_div];convert h using 1;ring)
    simpa only [one_mul] using H
  simp only [wtD,wtB,abs_neg,abs_div,abs_mul,abs_of_nonneg (wt0pos a ht),abs_of_pos (exp_pos _),abs_of_pos ht]
  calc _ = wt0 a t*(exp (-u/t)/t) := by ring
       _ ≤ wt0 a t*(1/u) := mul_le_mul_of_nonneg_left hu' (wt0pos a ht)
       _ = _ := by ring

private theorem slope_integral_core {a b:ℝ}(ha:0<a)(hb:0<b) :
    IntegrableOn (wtD a b) (Ioi 0) ∧ HasDerivAt (modeProfile a) ((∫t in Ioi 0,wtD a b t)/Gamma a) b := by
  have h0 : IntegrableOn (wt0 a) (Ioi 0) := Integrable.of_integral_ne_zero ((mass0 ha) ▸ (Gamma_pos_of_pos ha).ne')
  have hu : IntegrableOn (wtB a b) (Ioi 0) := by
    apply h0.mono' (show Measurable (wtB a b) by unfold wtB wt0;fun_prop).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    rw [Real.norm_eq_abs,wtB,abs_mul,abs_of_nonneg (wt0pos a ht),abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_right (wt0pos a ht) (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (le_of_lt ht)))
  have hdiff (u t:ℝ): HasDerivAt (fun v=>wtB a v t) (wtD a u t) u := by
    apply ((((hasDerivAt_id u).neg.div_const t).exp).const_mul (wt0 a t)).congr_deriv
    unfold wtD wtB;dsimp;ring
  obtain ⟨hdi,hd⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioi (0:ℝ)))
    (F:=wtB a) (F':=wtD a) (bound:=fun t=>wt0 a t/(b/2)) (Ioi_mem_nhds (half_lt_self hb))
    (Eventually.of_forall (fun u=>(show Measurable (wtB a u) by unfold wtB wt0;fun_prop).aestronglyMeasurable))
    hu (show Measurable (wtD a b) by unfold wtD wtB wt0;fun_prop).aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      intro u huu;have hup:=lt_trans (half_pos hb) huu
      exact (wtBslope hup ht).trans (div_le_div_of_nonneg_left (wt0pos a ht) (half_pos hb) (le_of_lt huu)))
    (h0.div_const _) (Eventually.of_forall (fun t u _=>hdiff u t))
  have he : modeProfile a=fun v=>(∫t in Ioi 0,wtB a v t)/Gamma a := by
    funext v;unfold modeProfile;congr 1;apply setIntegral_congr_fun measurableSet_Ioi;intro t ht
    dsimp only;unfold wtB wt0;rw [show -t-v/t= -t+(-v/t) by ring,exp_add];ring
  rw [he];exact ⟨hdi,hd.div_const _⟩

/-- True Schwinger derivative for arbitrary positive order, including orders ≤1. -/
theorem modeProfile_schwinger_derivative {a b:ℝ}(ha:0<a)(hb:0<b) :
    HasDerivAt (modeProfile a) (-(∫t:ℝ in Ioi 0,t^(a-1)*exp (-t-b/t)/t)/Gamma a) b := by
  apply (slope_integral_core ha hb).2.congr_deriv
  congr 1;rw[←integral_neg];apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht;dsimp only;unfold wtD wtB wt0;rw [show -t-b/t= -t+(-b/t) by ring,exp_add];ring

theorem modeProfile_slope_control {a b:ℝ}(ha:0<a)(hb:0<b) :
    DifferentiableAt ℝ (modeProfile a) b ∧ |deriv (modeProfile a) b|≤1/b := by
  have h0 : IntegrableOn (wt0 a) (Ioi 0) := Integrable.of_integral_ne_zero ((mass0 ha) ▸ (Gamma_pos_of_pos ha).ne')
  obtain ⟨hdi,hd⟩:=slope_integral_core ha hb
  constructor
  · exact hd.differentiableAt
  · rw [hd.deriv,abs_div,abs_of_pos (Gamma_pos_of_pos ha),div_le_div_iff₀ (Gamma_pos_of_pos ha) hb,one_mul]
    have hib : |∫t in Ioi 0,wtD a b t|≤Gamma a/b := by
      change ‖∫t in Ioi 0,wtD a b t‖≤_
      apply (norm_integral_le_integral_norm _).trans
      rw [←mass0 ha,←integral_div]
      apply integral_mono_ae hdi.norm (h0.div_const _)
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht using wtBslope hb ht
    exact (le_div_iff₀ hb).mp hib

@[fun_prop] theorem modeProfile_deriv_meas (a:ℝ):Measurable (deriv (modeProfile a)) := measurable_deriv _

/-- L¹ amplitudes suffice for the ordinary derivative at **any z>0**.
The w from ∂z(wz²) cancels the uniform inverse-b slope bound. -/
theorem packet_radial_derivative {a z:ℝ}(ha:0<a)(hz:0<z){A:E3→ℝ}(hA:Measurable A)(hi:Integrable A) :
    Integrable (fun ξ:E3=>A ξ*deriv (modeProfile a) (physicalFrequencySq ξ*z^2)*(physicalFrequencySq ξ*(2*z))) ∧
    HasDerivAt (fun t:ℝ=>∫ξ:E3,A ξ*modeProfile a (physicalFrequencySq ξ*t^2))
      (∫ξ:E3,A ξ*deriv (modeProfile a) (physicalFrequencySq ξ*z^2)*(physicalFrequencySq ξ*(2*z))) z := by
  let F:=fun (u:ℝ)(ξ:E3)=>A ξ*modeProfile a (physicalFrequencySq ξ*u^2)
  let F':=fun (u:ℝ)(ξ:E3)=>A ξ*deriv (modeProfile a) (physicalFrequencySq ξ*u^2)*(physicalFrequencySq ξ*(2*u))
  have hF (u:ℝ):Measurable (F u) := hA.mul ((modeProfile_measurable a).comp (by fun_prop))
  have hF' (u:ℝ):Measurable (F' u) := (hA.mul ((modeProfile_deriv_meas a).comp (by fun_prop))).mul (by fun_prop)
  have hFi:Integrable (F z) := by
    apply hi.mul_bdd ((modeProfile_measurable a).comp (show Measurable (fun ξ:E3=>physicalFrequencySq ξ*z^2) by fun_prop)).aestronglyMeasurable
    exact Eventually.of_forall (fun ξ=>by have H:=modeProfile_mem_unit ha (mul_nonneg (frequency_nonneg ξ) (sq_nonneg z));exact (abs_of_nonneg H.1).le.trans H.2)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F') (bound:=fun ξ:E3=>|A ξ| *(4/z))
    (Ioi_mem_nhds (half_lt_self hz)) (Eventually.of_forall (fun u=>(hF u).aestronglyMeasurable)) hFi
    (hF' z).aestronglyMeasurable _ (hi.norm.mul_const _) _
  · filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
    intro u hu;have hup:=lt_trans (half_pos hz) hu;let w:=physicalFrequencySq ξ;have hp:0<w:=frequency_pos hξ
    change |A ξ*deriv (modeProfile a) (w*u^2)*(w*(2*u))|≤_
    rw [abs_mul,abs_mul,abs_of_pos (mul_pos hp (by positivity)),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have H:=mul_le_mul_of_nonneg_right (modeProfile_slope_control ha (mul_pos hp (sq_pos_of_pos hup))).2 (mul_pos hp (show 0<2*u by positivity)).le
    apply H.trans
    apply (le_div_iff₀ hz).2
    field_simp[hp.ne',hup.ne'];nlinarith [show z/2<u from hu]
  · filter_upwards [volume.ae_ne (0:E3)] with ξ hξ
    intro u hu;have hup:=lt_trans (half_pos hz) hu;let w:=physicalFrequencySq ξ;have hp:0<w:=frequency_pos hξ
    have hw : HasDerivAt (fun t:ℝ=>w*t^2) (w*(2*u)) u := by apply ((hasDerivAt_pow 2 u).const_mul w).congr_deriv;norm_num
    apply (((modeProfile_slope_control ha (mul_pos hp (sq_pos_of_pos hup))).1.hasDerivAt.comp u hw).const_mul (A ξ)).congr_deriv
    dsimp[F'];ring

#print axioms packet_radial_derivative
end
end AdS4CFT3.Scalar
