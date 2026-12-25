import AdS4CFT3.ThermalCFTTransform

/-! Absolute integrability over the complete three-dimensional boundary chart;
this upgrades the iterated transform to its native product-volume integral. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real MeasureTheory Filter Set
open scoped Topology
noncomputable section

lemma line_zero_real (m u:ℝ):lineKernel m 0 u=Complex.ofReal ((twocosh u)^(-m)):=by
  unfold lineKernel oscillate;simp only[Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul];rw[←Complex.ofReal_neg,posPower_real _ (twocosh_pos _)]
lemma line_bound {m:ℝ}(hm:0<m)(u:ℝ):‖lineKernel m 0 u‖≤1:=by
  rw[line_zero_real,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (twocosh_pos _) _)]
  apply Real.rpow_le_one_of_one_le_of_nonpos _ (neg_nonpos.mpr hm.le);unfold twocosh;linarith[Real.one_le_cosh (u/2)]

lemma density_horizontal (d xi ω t v x:ℝ):cftDensity d xi ω t v x=((Real.exp (-v):ℂ)*oscillate ω t*testH xi v*((Real.exp v^d:ℝ):ℂ))*Complex.ofReal ((transverseMass v t+x^2)^(-d)):=by
  unfold cftDensity;rw[kernel_chart,Complex.ofReal_mul];ring
lemma density_horizontal_int {d:ℝ}(hd:1/2<d)(xi ω t v:ℝ):Integrable (cftDensity d xi ω t v):=by
  simp_rw[funext (density_horizontal d xi ω t v)];exact (horizontal_integral hd (mass_pos v t)).1.ofReal.const_mul _
lemma density_zero_is_norm (d xi ω t v x:ℝ):Complex.ofReal ‖cftDensity d xi ω t v x‖=cftDensity d 0 0 t v x:=by
  rw[norm_cftDensity];apply Complex.ext
  · simp
  · have Z:testH 0 v=Complex.ofReal ((Real.exp v)^(1/2:ℝ)):=by unfold testH horoExp;simp only[Complex.ofReal_zero,mul_zero,add_zero];convert posPower_real (1/2:ℝ) (Real.exp_pos v) using 1 <;> push_cast <;> rfl
    simp [cftDensity,Z,oscillate,Complex.mul_im,Complex.mul_re,←Complex.ofReal_neg,←Complex.ofReal_exp]

def chartDensity (d xi ω:ℝ)(z:ℝ×ℝ×ℝ):ℂ:=cftDensity d xi ω z.1 z.2.1 z.2.2
lemma chart_meas (d xi ω:ℝ):Measurable (chartDensity d xi ω):=by
  unfold chartDensity;simp only[density_horizontal];unfold oscillate testH posPower transverseMass twocosh;fun_prop

private lemma slice_norm {d:ℝ}(hd:1/2<d)(xi ω t:ℝ):Integrable (fun v:ℝ=>∫x:ℝ,‖cftDensity d xi ω t v x‖):=by
  let m:=d-1/2
  have hm:0<m:=sub_pos.mpr hd
  have M:Measurable (fun v:ℝ=>lineKernel m 0 (v-t)):= (line_meas _ _).comp (measurable_id.sub_const t)
  have J:Integrable (fun v:ℝ=>lineKernel m 0 (v+t)*lineKernel m 0 (v-t)):=((line_integrable hm 0).comp_add_right t).mul_bdd M.aestronglyMeasurable (Eventually.of_forall fun v=>line_bound hm _)
  have K:= (J.const_mul (transverseConst d:ℂ)).re
  apply K.congr;apply Eventually.of_forall;intro v
  have H:=(horocycle_integral hd 0 0 t v);simp only[Kplus,Kminus,add_zero,sub_self,zero_div] at H
  change ((transverseConst d:ℂ)*(lineKernel m 0 (v+t)*lineKernel m 0 (v-t))).re=_
  rw[←H];symm;calc _=∫x:ℝ,(cftDensity d 0 0 t v x).re:=by simp only[norm_cftDensity]
                     _=_:=integral_re (density_horizontal_int hd 0 0 t v)

set_option maxHeartbeats 700000 in
lemma chart_slice_integrable {d:ℝ}(hd:1/2<d)(xi ω t:ℝ):Integrable (fun p:ℝ×ℝ=>cftDensity d xi ω t p.1 p.2) (volume.prod volume):=by
  let f:ℝ×ℝ→ℂ:=fun p=>cftDensity d xi ω t p.1 p.2
  have M:Measurable f:=by unfold f;simp only[density_horizontal];unfold oscillate testH posPower transverseMass twocosh;fun_prop
  apply (integrable_prod_iff (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ)) (f:=f) M.aestronglyMeasurable).mpr
  constructor
  · apply Eventually.of_forall;intro v;exact density_horizontal_int hd xi ω t v
  · exact slice_norm hd xi ω t

lemma boundary_static_ne {d:ℝ}(hd:1/2<d):cftHalfTransform d 0 0 ≠0:=by
  have V:0<transverseConst d:=AdS4CFT3.AdSContactThree.beta_pos (by norm_num) (sub_pos.mpr hd)
  have D:Complex.Gamma ((d-1/2:ℝ):ℂ)≠0:=Complex.Gamma_ne_zero_of_re_pos (sub_pos.mpr hd)
  have N(k:ℝ):Complex.normSq (Complex.Gamma (lineArg (d-1/2) k))≠0:=(Complex.normSq_pos.mpr (Complex.Gamma_ne_zero_of_re_pos (by simp[lineArg];linarith))).ne'
  rw[boundary_transform hd];exact div_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (Complex.ofReal_ne_zero.mpr V.ne') two_ne_zero) (Complex.ofReal_ne_zero.mpr (N _))) (Complex.ofReal_ne_zero.mpr (N _))) (pow_ne_zero _ D)

theorem chart_integrable {d:ℝ}(hd:1/2<d)(xi ω:ℝ):Integrable (chartDensity d xi ω) (volume.prod (volume.prod volume)):=by
  let F:=fun t:ℝ=>∫p:ℝ×ℝ,‖cftDensity d xi ω t p.1 p.2‖ ∂volume.prod volume
  have E(t:ℝ):F t=∫v:ℝ,∫x:ℝ,‖cftDensity d xi ω t v x‖:=integral_prod _ (chart_slice_integrable hd xi ω t).norm
  have Z:Complex.ofReal (∫t:ℝ,F t)=cftHalfTransform d 0 0:=by
    simp_rw[show F=fun t:ℝ=>∫v:ℝ,∫x:ℝ,‖cftDensity d xi ω t v x‖ from funext E];unfold cftHalfTransform
    simp_rw[←complex_integral_real,density_zero_is_norm]
  have H:Integrable F:=Integrable.of_integral_ne_zero (by intro h;rw[h,Complex.ofReal_zero] at Z;exact boundary_static_ne hd Z.symm)
  apply (integrable_prod_iff (chart_meas d xi ω).aestronglyMeasurable).mpr
  exact ⟨Eventually.of_forall (chart_slice_integrable hd xi ω),H⟩

theorem chart_integral {d:ℝ}(hd:1/2<d)(xi ω:ℝ):(∫z:ℝ×ℝ×ℝ,chartDensity d xi ω z ∂volume.prod (volume.prod volume))=cftHalfTransform d xi ω:=by
  rw[integral_prod _ (chart_integrable hd xi ω)];unfold chartDensity cftHalfTransform;congr 1;funext t;exact integral_prod _ (chart_slice_integrable hd xi ω t)

#print axioms chart_integral
#print axioms chart_integrable
end
end AdS4CFT3.Scalar.Thermal
