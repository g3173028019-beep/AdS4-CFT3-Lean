import AdS4CFT3.ThermalConformalProject

/-! The null-cone distribution at conformal mass is controlled jointly
in both remaining variables. The finite-ε spatial integral is never taken
to be its singular pointwise edge value. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology UpperHalfPlane
noncomputable section

def nullDom (p:ℝ×ℝ):ℝ:=2*Real.pi*(nullWeight (1/2) (p.2+p.1)*nullWeight (1/2) (p.1-p.2))
lemma nullDom_int :Integrable nullDom (volume.prod volume):=by
  have H:=nullWeight_int (by norm_num:0<(1/2:ℝ)) (by norm_num)
  exact (null_product_integrable (nullWeight_meas (1/2)) (nullWeight_meas (1/2)) H H).const_mul _
lemma projected_meas (xi:ℝ)(ω:ℂ)(σ:ℝ):Measurable (projectedRetarded xi ω σ):=by
  unfold projectedRetarded;apply Measurable.ite (measurableSet_lt measurable_const measurable_fst) _ measurable_const
  unfold testH posPower nullProfile chordSize projectedA projectedB coneWidth;fun_prop
set_option maxHeartbeats 600000 in
lemma project_pref_bound {ω:ℂ}(hω:0≤ω.im){t:ℝ}(ht:0≤t)(xi v:ℝ):
    ‖(2:ℂ)*Complex.exp (I*ω*(t:ℂ))*testH xi v‖≤2*Real.exp (v*(1/2)):=by
  have K:‖testH xi v‖=(Real.exp v)^(1/2:ℝ):=by rw[testH,posPower_norm _ (Real.exp_pos _)];simp [horoExp,Complex.mul_re]
  have E:‖Complex.exp (I*ω*(t:ℂ))‖≤1:=by rw[Complex.norm_exp,Real.exp_le_one_iff];simp only[Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,mul_zero,sub_zero,zero_sub];exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hω) ht
  rw[norm_mul,norm_mul,K,←Real.exp_mul,show ‖(2:ℂ)‖=2 by norm_num];exact mul_le_mul_of_nonneg_right (by linarith : 2*‖Complex.exp (I*ω*(t:ℂ))‖≤2) (Real.exp_pos _).le

lemma projected_dominated {σ:ℝ}{ω:ℂ}(hσ:σ∈Ioo 0 Real.pi)(hω:0≤ω.im)(xi:ℝ)(p:ℝ×ℝ)(hm:coneMass p.1 p.2≠0):
    ‖projectedRetarded xi ω σ p‖≤nullDom p:=by
  let t:=p.1;let v:=p.2; by_cases T:0<p.1
  · rw[projectedRetarded,if_pos T,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (nullProfile_nonneg _ _)]
    have L:=nullProfile_le (a:=projectedA t v σ) (projectedB_pos T hσ v)
    have S:chordSize (projectedA t v σ) (projectedB t v σ)^(-(1/2):ℝ)≤|coneMass t v|^(-(1/2):ℝ):=Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hm) (projected_size_bound t v σ) (by norm_num)
    have K:=L.trans (mul_le_mul_of_nonneg_left S Real.pi_pos.le)
    calc _≤(2*Real.exp (v*(1/2)))*(Real.pi*|coneMass t v|^(-(1/2):ℝ)):=mul_le_mul (project_pref_bound hω T.le xi v) K (nullProfile_nonneg _ _) (by positivity)
         _=nullDom p:=by unfold nullDom;rw[add_comm p.2 p.1,←envelope_mass_cancel];unfold t v;ring
  · rw[projectedRetarded,if_neg T,norm_zero];unfold nullDom nullWeight;positivity

lemma projected_conformal_int {σ:ℝ}{ω:ℂ}(hσ:σ∈Ioo 0 Real.pi)(hω:0≤ω.im)(xi:ℝ):
    Integrable (projectedRetarded xi ω σ) (volume.prod volume):=by
  apply nullDom_int.mono' (projected_meas xi ω σ).aestronglyMeasurable
  filter_upwards [coneMass_ae_ne] with p h using projected_dominated hσ hω xi p h

lemma conformal_bulk_measure {σ:ℝ}{ω:ℂ}(hσ:σ∈Ioo 0 Real.pi)(hω:0≤ω.im)(xi:ℝ):
    Integrable (regulatedRetarded 1 xi ω σ) ((volume.prod volume).prod volume):=by
  apply (integrable_prod_iff (regulated_meas 1 xi ω σ).aestronglyMeasurable).mpr;constructor
  · exact Eventually.of_forall fun p=>conformal_x_integrable hσ xi p.1 p.2 ω
  · change Integrable (fun p:ℝ×ℝ=>∫x:ℝ,‖regulatedRetarded 1 xi ω σ ((p.1,p.2),x)‖) (volume.prod volume)
    simp only[conformal_norm_projection hσ,Prod.mk.eta];exact (projected_conformal_int hσ hω xi).norm

theorem conformal_finite_fubini {σ:ℝ}{ω:ℂ}(hσ:σ∈Ioo 0 Real.pi)(hω:0≤ω.im)(xi:ℝ):
    (∫p:(ℝ×ℝ)×ℝ,regulatedRetarded 1 xi ω σ p ∂(volume.prod volume).prod volume)=∫p:ℝ×ℝ,projectedRetarded xi ω σ p ∂volume.prod volume:=by
  rw[integral_prod _ (conformal_bulk_measure hσ hω xi)];apply integral_congr_ae;filter_upwards with p;exact conformal_projection hσ xi p.1 p.2 ω

lemma projected_edge_cont {xi:ℝ}{ω:ℂ}(p:ℝ×ℝ)(h:coneMass p.1 p.2≠0):ContinuousAt (fun σ:ℝ=>projectedRetarded xi ω σ p) Real.pi:=by
  by_cases T:0<p.1
  · have H:chordSize (projectedA p.1 p.2 Real.pi) (projectedB p.1 p.2 Real.pi)≠0:=by rw[projectedA_edge,projectedB_edge];simpa[chordSize,Real.sqrt_sq_eq_abs] using h
    have J:ContinuousAt (fun σ:ℝ=>(projectedA p.1 p.2 σ,projectedB p.1 p.2 σ)) Real.pi:=by unfold projectedA projectedB coneWidth;fun_prop
    simp only[projectedRetarded,if_pos T];exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp ((nullProfile_cont H).comp (x:=Real.pi) (f:=fun σ=>(projectedA p.1 p.2 σ,projectedB p.1 p.2 σ)) J))
  · simp only[projectedRetarded,if_neg T];exact continuousAt_const

theorem conformal_integrated_edge {ω:ℂ}(hω:0≤ω.im)(xi:ℝ):
    Tendsto (fun σ:ℝ=>∫p:(ℝ×ℝ)×ℝ,regulatedRetarded 1 xi ω σ p ∂(volume.prod volume).prod volume) (𝓝[<] Real.pi) (𝓝 (∫p:ℝ×ℝ,projectedRetarded xi ω Real.pi p ∂volume.prod volume)):=by
  have H:Tendsto (fun σ:ℝ=>∫p:ℝ×ℝ,projectedRetarded xi ω σ p ∂volume.prod volume) (𝓝[<] Real.pi) (𝓝 (∫p:ℝ×ℝ,projectedRetarded xi ω Real.pi p ∂volume.prod volume)):=by
    apply tendsto_integral_filter_of_dominated_convergence nullDom _ _ nullDom_int
    · filter_upwards [coneMass_ae_ne] with p h;exact (projected_edge_cont p h).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards with σ;exact (projected_meas xi ω σ).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with σ hσ;filter_upwards [coneMass_ae_ne] with p h;exact projected_dominated hσ hω xi p h
  apply H.congr';filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with σ hσ using (conformal_finite_fubini hσ hω xi).symm

#print axioms conformal_integrated_edge
end
end AdS4CFT3.Scalar.Thermal
