import AdS4CFT3.ThermalCausalMatch

/-! Absolute convergence of the full real-time cone integral, before any
choice of integration order. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

/-- The invertible null shear transports integrable separated factors to
integrable functions jointly in time and height. -/
lemma null_product_integrable {f g:ℝ→ℝ}(mf:Measurable f)(mg:Measurable g)(hf:Integrable f)(hg:Integrable g):
    Integrable (fun p:ℝ×ℝ=>f (p.2+p.1)*g (p.1-p.2)) (volume.prod volume):=by
  let P:=fun p:ℝ×ℝ=>f (2*p.1+p.2)*g (-p.2)
  have M:Measurable P:=by unfold P;fun_prop
  have T(v:ℝ):(∫t:ℝ,‖P (t,v)‖)=((2:ℝ)⁻¹*(∫t:ℝ,‖f t‖))*‖g (-v)‖:=by
    have E:=Measure.integral_comp_mul_left (fun t:ℝ=>‖f (t+v)‖) 2
    simp only[P,norm_mul,integral_mul_const];congr 1
    have W:=integral_add_right_eq_self (fun t:ℝ=>‖f t‖) v (μ:=volume)
    simpa only[W,abs_of_pos (by norm_num:(0:ℝ)<2⁻¹),smul_eq_mul] using E
  have H:Integrable P (volume.prod volume):=by
    apply (integrable_prod_iff' M.aestronglyMeasurable).mpr;constructor
    · exact Eventually.of_forall fun v=>(((hf.comp_add_right v).comp_mul_left' (by norm_num:(2:ℝ)≠0)).mul_const (g (-v)))
    · change Integrable (fun v:ℝ=>∫t:ℝ,‖P (t,v)‖);simp only[T];exact hg.comp_neg.norm.const_mul _
  have J:=(measurePreserving_prod_neg_add (volume:Measure ℝ) volume).integrable_comp_of_integrable H
  apply J.congr;filter_upwards with p
  change f (2*p.1+(-p.1+p.2))*g (-(-p.1+p.2))=f (p.2+p.1)*g (p.1-p.2);ring_nf

lemma causal_abs_le {k:ℂ}(hk:0≤k.im)(m u:ℝ):‖causalLine m k u‖≤‖causalLine m 0 u‖:=by
  by_cases h:0<u
  · rw[causal_on h,causal_on h,norm_mul,norm_mul,Complex.norm_exp];simp only[mul_zero,zero_mul,Complex.exp_zero,norm_one,one_mul]
    apply mul_le_of_le_one_left (norm_nonneg _);rw[Real.exp_le_one_iff];simp [Complex.mul_re,Complex.mul_im];nlinarith
  · have W:u∉Ioi (0:ℝ):=h;simp[causalLine,indicator_of_notMem W]

def causalProduct (d xi:ℝ)(ω:ℂ)(p:(ℝ×ℝ)×ℝ):ℂ:=causalDensity d xi ω p.1.1 p.1.2 p.2
lemma causal_product_meas (d xi:ℝ)(ω:ℂ):Measurable (causalProduct d xi ω):=by
  have A:MeasurableSet {p:(ℝ×ℝ)×ℝ|p.2^2<coneMass p.1.1 p.1.2}:=by unfold coneMass twoSinh;apply measurableSet_lt <;> fun_prop
  have C:Measurable (fun p:(ℝ×ℝ)×ℝ=>coneSlice d (coneMass p.1.1 p.1.2) p.2):=by
    unfold coneSlice;simp only[Set.indicator,Set.mem_ofPred_eq];apply Measurable.ite A _ measurable_const;unfold coneMass twoSinh;fun_prop
  unfold causalProduct causalDensity;apply Measurable.ite _ _ measurable_const
  · have P:MeasurableSet {p:(ℝ×ℝ)×ℝ|0<p.1.1+p.1.2}:=measurableSet_lt measurable_const (by fun_prop)
    have Q:MeasurableSet {p:(ℝ×ℝ)×ℝ|0<p.1.1-p.1.2}:=measurableSet_lt measurable_const (by fun_prop)
    exact P.inter Q
  · apply Measurable.mul _ (Complex.measurable_ofReal.comp C);unfold conePref testH posPower;fun_prop
lemma horizontal_causal_int {d:ℝ}(hD:d<1)(xi:ℝ)(ω:ℂ)(t v:ℝ):Integrable (causalDensity d xi ω t v):=by
  change Integrable (fun x:ℝ=>causalDensity d xi ω t v x)
  by_cases W:0<t+v ∧ 0<t-v
  · simp only[causalDensity,if_pos W];exact (cone_integrable (coneMass_pos W.1 W.2) hD).ofReal.const_mul _
  · simp only[causalDensity,if_neg W];exact integrable_zero ..
lemma causal_norm_slice {d:ℝ}(hD:d<1)(xi:ℝ)(ω:ℂ)(t v:ℝ):
    (∫x:ℝ,‖causalDensity d xi ω t v x‖)=‖∫x:ℝ,causalDensity d xi ω t v x‖:=by
  by_cases W:0<t+v ∧ 0<t-v
  · simp only[causalDensity,if_pos W,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (coneSlice_nonneg d _ _),integral_const_mul,complex_integral_real,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (coneSlice_nonneg d _))]
  · simp only[causalDensity,if_neg W,norm_zero,integral_zero,integrable_zero]

theorem causal_product_integrable {d:ℝ}{ω:ℂ}(hd:1/2<d)(hD:d<1)(hω:0≤ω.im)(xi:ℝ):
    Integrable (causalProduct d xi ω) ((volume.prod volume).prod volume):=by
  let m:=d-1/2;have hm:0<m:=sub_pos.mpr hd;have hm1:m<1:=by unfold m;linarith
  have V:=causal_line_integrable (by rw[retArg_re];simp;linarith : 0<(retArg m 0).re) hm1
  have M:=causal_product_meas d xi ω
  have J:=null_product_integrable (causal_meas m 0).norm (causal_meas m 0).norm V.norm V.norm
  apply (integrable_prod_iff M.aestronglyMeasurable).mpr;constructor
  · exact Eventually.of_forall fun p=>horizontal_causal_int hD xi ω p.1 p.2
  · apply (J.const_mul (coneBeta d)).mono' M.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards with p;change ‖∫x:ℝ,‖causalDensity d xi ω p.1 p.2 x‖‖≤_
    rw[Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>norm_nonneg _)),causal_norm_slice hD,causal_horocycle hD,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (coneBeta_pos hD)]
    apply mul_le_mul_of_nonneg_left _ (coneBeta_pos hD).le
    apply mul_le_mul (causal_abs_le (by simpa [retKp] using (by linarith:0≤ω.im/2)) _ _) (causal_abs_le (by simpa [retKm] using (by linarith:0≤ω.im/2)) _ _) (norm_nonneg _) (norm_nonneg _)

theorem causal_full_measure {d:ℝ}{ω:ℂ}(hd:1/2<d)(hD:d<1)(hω:0≤ω.im)(xi:ℝ):
    Complex.ofReal (2*Real.sin (Real.pi*d))*(∫p:(ℝ×ℝ)×ℝ,causalProduct d xi ω p ∂(volume.prod volume).prod volume)=retardedChart d xi ω:=by
  let H:=causal_product_integrable hd hD hω xi
  rw[integral_prod _ H,integral_prod _ H.integral_prod_left];rfl

#print axioms causal_full_measure
end
end AdS4CFT3.Scalar.Thermal
