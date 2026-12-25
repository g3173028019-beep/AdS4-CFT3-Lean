import AdS4CFT3.ThermalHairPolarUVMetricNormals

/-!
# The compact-harmonic boundary shift is fixed by the boundary metric source

The time momentum constraint gives (r²J)′=rE_J.
The residual decomposition fixes the limit of this derivative to
2z C_boundary. A complex-valued derivative-average argument, which
does not require an assumed limit for rJ, gives rJ→2z C_boundary.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton Real
open scoped Topology

theorem derivative_average {c : ℝ} {F G : ℝ→ℂ} {L : ℂ} (J : ∀r,c<r → HasDerivAt F (G r) r)
    (T : Tendsto G atTop (𝓝 L)) : Tendsto (fun r : ℝ=>F r/(r:ℂ)) atTop (𝓝 L) := by
  apply Metric.tendsto_nhds.mpr;intro ε ep
  obtain ⟨b,H⟩:=eventually_atTop.mp (Metric.tendsto_nhds.mp T (ε/3) (by positivity))
  let a:=max (max 1 b) (c+1)
  have ca:c<a:=(lt_add_one _).trans_le (le_max_right ..)
  have ba:b≤a:=(le_max_right ..).trans (le_max_left ..)
  have ap:0<a:=zero_lt_one.trans_le ((le_max_left ..).trans (le_max_left ..))
  let U:=fun t : ℝ=>F t-L*(t:ℂ)
  have K (r : ℝ) (p : a≤r) : HasDerivAt U (G r-L) r:=by
    have x:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
    simpa only [mul_one] using (J r (ca.trans_le p)).fun_sub (x.const_mul L)
  have K0:Tendsto (fun r : ℝ=>‖U a‖*r⁻¹) atTop (𝓝 0):=by simpa only [mul_zero] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).const_mul ‖U a‖
  filter_upwards [eventually_ge_atTop a,K0.eventually (Iio_mem_nhds (by positivity : (0:ℝ)<ε/3))] with r p bound
  have rp:=ap.trans_le p
  have mv:=norm_image_sub_le_of_norm_deriv_le_segment' (fun t (h : t∈Icc a r)=>(K t h.1).hasDerivWithinAt)
    (fun t h=>((dist_eq_norm (G t) L) ▸ H t (ba.trans h.1)).le) r (right_mem_Icc.mpr p)
  have h:‖U r‖≤(ε/3)*(r-a)+‖U a‖:=(norm_le_norm_sub_add (U r) (U a)).trans (add_le_add mv (le_refl _))
  rw [dist_eq_norm]
  have eq:F r/(r:ℂ)-L=U r/(r:ℂ):=by dsimp [U];field_simp [Complex.ofReal_ne_zero.mpr rp.ne']
  rw [eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
  apply (div_lt_iff₀ rp).mpr
  have small:‖U a‖<(ε/3)*r:=(div_lt_iff₀ rp).mp (by simpa only [div_eq_mul_inv] using bound)
  nlinarith [mul_pos ap ep,mul_pos rp ep]

theorem shifted_source {R : ℝ} {S : ℝ→ℝ} {z : ℂ} {y f : ℝ→Vec}
    (B : BoundedEvolution R y f) (F : MetricForce R S z y f) (S0 : Tendsto (fun r=>S r/r^2) atTop (𝓝 1)) :
    let m:=limUnder atTop (fun r=>y r 2)
    Tendsto (fun r : ℝ=>(r:ℂ)*y r 1) atTop (𝓝 (2*z*m)) := by
  obtain ⟨c,c1,rc,K,k,H⟩:=F.tail
  let m:=limUnder atTop (fun r=>y r 2)
  let g:=fun r : ℝ=>2*z*y r 2/((r:ℂ)*((S r:ℂ)/(r:ℂ)^2))
  have s:Tendsto (fun r : ℝ=>(S r:ℂ)/(r:ℂ)^2) atTop (𝓝 1):=by simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (1:ℝ)).comp S0
  have err:Tendsto (fun r : ℝ=>(r:ℂ)*(f r 1-g r)) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have t:=tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4))
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _
      (show Tendsto (fun r : ℝ=>K*(r^(3/4:ℝ))⁻¹) atTop (𝓝 0) by simpa only [Function.comp_def,mul_zero] using t.const_mul K)
    filter_upwards [eventually_ge_atTop c] with r p
    have rp:=zero_lt_one.trans (c1.trans_le p)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp]
    apply (mul_le_mul_of_nonneg_left (H r p).2.2 rp.le).trans_eq
    rw [show (7/4:ℝ)=1+3/4 by norm_num,Real.rpow_add rp,Real.rpow_one]
    field_simp [rp.ne',(Real.rpow_pos_of_pos rp (3/4:ℝ)).ne'] <;> ring
  have M:=conformal_source_limit B
  have target:Tendsto (fun r : ℝ=>(r:ℂ)*f r 1) atTop (𝓝 (2*z*m)):=by
    apply (show Tendsto (fun r : ℝ=>(r:ℂ)*(f r 1-g r)+2*z*y r 2/((S r:ℂ)/(r:ℂ)^2)) atTop (𝓝 (2*z*m)) by
      simpa only [m,Pi.div_apply,div_one,zero_add] using err.add ((M.const_mul (2*z)).div s one_ne_zero)).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ),s.eventually_ne one_ne_zero] with r rn sn
    dsimp [g];field_simp [Complex.ofReal_ne_zero.mpr rn,sn] <;> ring
  have j (r : ℝ) (p : c<r) :HasDerivAt (fun t : ℝ=>(t:ℂ)^2*y t 1) ((r:ℂ)*f r 1) r:=by
    have x:HasDerivAt (fun t : ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
    apply ((x.fun_pow 2).fun_mul (hasDerivAt_pi.mp (B.velocity r (rc.trans p)) 1)).congr_deriv
    change 2*(r:ℂ)^(2-1)*1*y r 1+(r:ℂ)^2*((r:ℂ)⁻¹*(-2*y r 1+f r 1))=_
    field_simp [Complex.ofReal_ne_zero.mpr (zero_lt_one.trans (c1.trans p)).ne'] <;> ring
  apply (derivative_average j target).congr'
  filter_upwards [eventually_ne_atTop (0:ℝ)] with r n;field_simp [Complex.ofReal_ne_zero.mpr n] <;> ring

#print axioms shifted_source
end AdS4CFT3.Scalar.Thermal.Polar.UV
