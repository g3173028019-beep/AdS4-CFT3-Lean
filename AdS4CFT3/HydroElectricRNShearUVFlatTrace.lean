import AdS4CFT3.HydroElectricRNShearUVHeightScheme
/-!
# From the analytic boundary pair to the flat-metric canonical quotient

A divergent contact multiplying the limiting source cannot simply be
moved through a quotient by the cutoff field. The derivative equation
implies the sharper boundary estimate r(H−H₀)→0. It permits the
quotient subtraction and fixes the finite term induced by the actual
RN optical height. All quantities here are complex and holomorphic on
the open causal half-plane; no Euclidean reality assumption is used.
-/
noncomputable section
set_option maxHeartbeats 430000
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
open AdS4CFT3.Scalar.Thermal

def flatStress {a:ℝ} (hot:a<3) (s:ℂ):ℂ:=heightStress hot s+s^2*(heightOffset a:ℂ)
def vacuumSubtracted {a:ℝ} (hot:a<3) (s:ℂ):ℂ:=flatStress hot s+s^3

theorem retarded_pair {a:ℝ} (hot:a<3) {s:ℂ} (sp:0≤s.re) (nz:s≠0):
    let A:=TensorModuli.source (rnAreal hot) s;let B:=TensorModuli.response (rnAreal hot) s
    A≠0 ∧ Tendsto (complexField hot s) atTop (𝓝 A) ∧
    Tendsto (fun r=>complexFlux hot s r-s^2*(Shear.height 1 (speed a) r:ℂ)*A) atTop (𝓝 B):=by
  have H:=TensorModuli.tensor_readout (rnAreal hot) (rnEnd hot) (fun _ _=>zero_le_one) sp nz
  refine ⟨H.2.1,H.2.2.1.congr' ?_,H.2.2.2.congr' ?_⟩
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with r h using (actual_transfer hot sp nz h).symm
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with r h
    have e:complexField hot s=ᶠ[𝓝 r]TensorModuli.incoming (rnAreal hot) s:=by
      filter_upwards [Ioi_mem_nhds h] with u hu using actual_transfer hot sp nz hu
    unfold complexFlux Jost.momentum TensorModuli.momentum Jost.principal
    push_cast;rw [e.deriv_eq]

theorem sharp_source_tail {a:ℝ} (hot:a<3) {s:ℂ} (sp:0≤s.re) (nz:s≠0):
    Tendsto (fun r:ℝ=>(r:ℂ)*(complexField hot s r-TensorModuli.source (rnAreal hot) s)) atTop (𝓝 0):=by
  let A:=TensorModuli.source (rnAreal hot) s;let B:=TensorModuli.response (rnAreal hot) s
  let L:=Shear.height 1 (speed a)
  obtain ⟨N,Y,P⟩:=retarded_pair hot sp nz
  have X:Tendsto (fun r:ℝ=>1/r) atTop (𝓝 0):=by simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have XC:Tendsto (fun r:ℝ=>(r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [one_div,Complex.ofReal_inv,Complex.ofReal_zero,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp X
  let U:=rnEnd hot
  have Lr:Tendsto (fun r:ℝ=>((L r:ℂ)/(r:ℂ))) atTop (𝓝 1):=by
    simpa only [L,Complex.ofReal_div,Complex.ofReal_one,Function.comp_def] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp (Shear.height_boundary U.radius U.speed U.positive U.unit).1
  have pR: Tendsto (fun r:ℝ=>complexFlux hot s r/(r:ℂ)) atTop (𝓝 (s^2*A)):=by
    have Z:=(P.mul XC).add ((Lr.const_mul (s^2)).mul_const A)
    simp only [mul_zero,zero_add,mul_one] at Z
    apply Z.congr';filter_upwards with r
    change (complexFlux hot s r-s^2*(L r:ℂ)*A)*(r:ℂ)⁻¹+s^2*((L r:ℂ)/(r:ℂ))*A=_
    ring
  have rU:Tendsto (fun r:ℝ=>(r:ℂ)/(speed a r:ℂ)) atTop (𝓝 0):=by
    have V:=X.div U.unit one_ne_zero;rw [zero_div] at V
    have C:=Complex.continuous_ofReal.continuousAt.tendsto.comp V
    rw [Complex.ofReal_zero] at C;apply C.congr'
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    change ((1/r/Shear.shearP (speed a) r:ℝ):ℂ)=_
    push_cast;unfold Shear.shearP;push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hr).ne',Complex.ofReal_ne_zero.mpr (speed_positive hot hr).ne'] <;>ring
  have j:Tendsto (fun r=>complexFlux hot s r/(speed a r:ℂ)) atTop (𝓝 0):=by
    have D:=pR.mul rU;rw [mul_zero] at D
    apply D.congr';filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    change complexFlux hot s r/(r:ℂ)*((r:ℂ)/(speed a r:ℂ))=_
    field_simp [Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hr).ne',Complex.ofReal_ne_zero.mpr (speed_positive hot hr).ne']
  have derivs:∀ᶠ r:ℝ in atTop,HasDerivAt (complexField hot s)
      (((1/r^2:ℝ):ℂ)*(complexFlux hot s r/(speed a r:ℂ))) r:=by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    have E:=((Jost.selected_spec (rnSeed hot) 1 sp).2.static (rnSeed hot)).field r hr
    apply E.hasDerivAt.congr_deriv;unfold complexFlux Jost.momentum Jost.principal complexField
    push_cast;field_simp [Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hr).ne',Complex.ofReal_ne_zero.mpr (speed_positive hot hr).ne'] <;>ring
  have C:=Shear.complex_height_correction (f:=fun r:ℝ=>r) (s:=fun _=>1) tendsto_id
    (.of_forall (fun r=>hasDerivAt_id' r)) (.of_forall (fun _=>one_ne_zero)) Y j derivs
  simpa only [neg_zero] using C

theorem flat_cutoff_limit {a:ℝ} (an:0≤a) (hot:a<3) {s:ℂ} (p:0≤s.re) (nz:s≠0):
    Tendsto (fun r:ℝ=>causalRatio hot r s-s^2*(r:ℂ)) atTop (𝓝 (flatStress hot s)):=by
  let A:=TensorModuli.source (rnAreal hot) s;let B:=TensorModuli.response (rnAreal hot) s
  let C:=(heightOffset a:ℂ);let L:=Shear.height 1 (speed a)
  obtain ⟨N,Y,P⟩:=retarded_pair hot p nz
  have h:=Complex.continuous_ofReal.continuousAt.tendsto.comp (measured_height_offset an hot)
  have w:=sharp_source_tail hot p nz
  have Z:=(((P.add ((h.const_mul (s^2)).mul_const A)).sub (w.const_mul (s^2))).div Y N)
  change Tendsto _ _ (𝓝 ((B+s^2*C*A-s^2*0)/A)) at Z
  have eq:(B+s^2*C*A-s^2*0)/A=flatStress hot s:=by
    change _=B/A+s^2*C;field_simp [show A≠0 from N] <;>ring
  rw [eq] at Z;apply Z.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have n:complexField hot s r≠0:=(no_retarded_source_zero hot p nz).2 r hr
  change (complexFlux hot s r-s^2*(L r:ℂ)*A+s^2*((L r-r:ℝ):ℂ)*A-s^2*((r:ℂ)*(complexField hot s r-A)))/complexField hot s r=_
  unfold causalRatio;push_cast;field_simp [n] <;>ring

end AdS4CFT3.Planar.Hydro.FluidGravity.ShearUV
