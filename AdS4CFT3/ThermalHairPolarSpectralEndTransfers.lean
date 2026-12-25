import AdS4CFT3.ThermalHairPolarSpectralStrongBF
import AdS4CFT3.ThermalHairPolarSpectralStressCoordinates
import AdS4CFT3.ThermalHairPolarFluxUVScalar

/-!
# Transfer of the common spectral estimates to physical BF and metric traces

This is a fixed-frequency identification lemma, not a new mode hypothesis.
The dimensionless Jordan trajectory contains C+H/2 rather than C, and
its fifth slot is not the original KG radial momentum. Recover the
physical endpoint quantities required by the symplectic flux proof
without assuming any asymptotic data for that proof itself.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Real UniformBoundary
open scoped Topology

theorem inverse_radius_at_infty : Tendsto (fun r : ℝ=>(r:ℂ)⁻¹) atTop (𝓝 0):=by
  simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_inv] using
    (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜:=ℝ))

theorem shifted_log_small {μ t : ℝ} (mp : 0<μ) (tp : 0<t) :
    Tendsto (fun r : ℝ=>Real.log (r/μ)/r^t) atTop (𝓝 0):=by
  have a:=(isLittleO_log_rpow_atTop tp).tendsto_div_nhds_zero
  have b:=(tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop tp)).const_mul (Real.log μ)
  apply (show Tendsto (fun r : ℝ=>Real.log r/r^t-Real.log μ*(r^t)⁻¹) atTop (𝓝 0) by
    simpa only [Function.comp_def,mul_zero,sub_zero] using a.sub b).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  rw [Real.log_div rp.ne' mp.ne'];ring

theorem power_error_vanishes {q : ℝ→ℂ} {L : ℂ} {k t : ℝ} (tp : 0<t)
    (cap : ∀ᶠ r : ℝ in atTop,‖q r-L‖≤k/r^t) : Tendsto q atTop (𝓝 L) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _)) cap
  simpa [Function.comp_def,div_eq_mul_inv] using
    (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop tp)).const_mul k

theorem WindowFlow.actual_weighted_limits {Ω : Set ℂ} {c M L : ℝ} {g : ℝ→Geo}
    {γ lam : ℂ} {y : ℂ→ℝ→Cell} (W : WindowFlow Ω c M L g γ lam y)
    {z : ℂ} (hz : z∈Ω) {μ : ℝ} (mp : 0<μ) :
    Tendsto (fun r : ℝ=>((r^(3/2:ℝ):ℝ):ℂ)*y z r 3-(Real.log (r/μ):ℂ)*terminal (slopeTrace y) z) atTop
      (𝓝 (scalePart μ y z)) ∧
    Tendsto (fun r : ℝ=>(Real.log (r/μ):ℂ)*(trueNormal y r z-terminal (slopeTrace y) z)) atTop (𝓝 0) := by
  constructor
  · apply power_error_vanishes (t:=1/8) (by norm_num)
    exact (eventually_ge_atTop c).mono (fun r h=>W.uniform_physical_value hz h mp)
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
      (g:=fun r : ℝ=>5*monitor c M L*(Real.log (r/μ)/r^(1/4:ℝ)))
    · filter_upwards [eventually_ge_atTop c,eventually_ge_atTop μ] with r hc hμ
      have pos : 0≤Real.log (r/μ):=Real.log_nonneg ((one_le_div mp).mpr hμ)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]
      exact (mul_le_mul_of_nonneg_left (W.true_normal_bound hz hc) pos).trans_eq (by ring)
    · simpa using (shifted_log_small mp (t:=1/4) (by norm_num)).const_mul (5*monitor c M L)

theorem scalar_unscaled_decay {μ : ℝ} (mp : 0<μ) {v : ℝ→ℂ} {α β : ℂ}
    (fit : Tendsto (fun r : ℝ=>((r^(3/2:ℝ):ℝ):ℂ)*v r-(Real.log (r/μ):ℂ)*α) atTop (𝓝 β)) :
    Tendsto (fun r : ℝ=>(r:ℂ)*v r) atTop (𝓝 0) := by
  have k:Tendsto (fun r : ℝ=>((r^(1/2:ℝ):ℝ):ℂ)⁻¹) atTop (𝓝 0):=by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (0:ℝ)).comp
      (tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)))
  have l:Tendsto (fun r : ℝ=>((Real.log (r/μ)/r^(1/2:ℝ):ℝ):ℂ)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp (shifted_log_small mp (t:=1/2) (by norm_num))
  apply (show Tendsto (fun r : ℝ=>(((r^(3/2:ℝ):ℝ):ℂ)*v r-(Real.log (r/μ):ℂ)*α)*((r^(1/2:ℝ):ℝ):ℂ)⁻¹+
       ((Real.log (r/μ)/r^(1/2:ℝ):ℝ):ℂ)*α) atTop (𝓝 0) by
    simpa using (fit.mul k).add (l.mul_const α)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r e
  rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add e,Real.rpow_one]
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos e (1/2:ℝ)).ne'] <;> ring

theorem physical_metric_trace {z m h j : ℂ} {w : ℝ→Cell}
    (shear : Tendsto (fun r : ℝ=>(r:ℂ)*w r 0) atTop (𝓝 h))
    (area : Tendsto (fun r : ℝ=>(r:ℂ)*(w r 2+w r 0/2-m)) atTop (𝓝 0))
    (momentum : Tendsto (fun r : ℝ=>(r:ℂ)^2*w r 1-2*z*(r:ℂ)*m) atTop (𝓝 j)) : MetricTrace z w m h j := by
  have size:Tendsto (fun r : ℝ=>(r:ℂ)*(w r 2-m)) atTop (𝓝 (-h/2)):=by
    apply (show Tendsto (fun r : ℝ=>(r:ℂ)*(w r 2+w r 0/2-m)-((r:ℂ)*w r 0)/2) atTop (𝓝 (-h/2)) by
      simpa only [zero_sub,neg_div] using area.sub (shear.div_const 2)).congr'
    filter_upwards with r;ring
  have ordinary:Tendsto (fun r=>w r 2) atTop (𝓝 m):=by
    apply (show Tendsto (fun r : ℝ=>((r:ℂ)*(w r 2-m))*(r:ℂ)⁻¹+m) atTop (𝓝 m) by
      simpa using (size.mul inverse_radius_at_infty).add_const m).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r n;field_simp [Complex.ofReal_ne_zero.mpr n] <;> ring
  have shift:Tendsto (fun r : ℝ=>(r:ℂ)*w r 1) atTop (𝓝 (2*z*m)):=by
    apply (show Tendsto (fun r : ℝ=>((r:ℂ)^2*w r 1-2*z*(r:ℂ)*m)*(r:ℂ)⁻¹+2*z*m) atTop (𝓝 (2*z*m)) by
      simpa using (momentum.mul inverse_radius_at_infty).add_const (2*z*m)).congr'
    filter_upwards [eventually_ne_atTop (0:ℝ)] with r n;field_simp [Complex.ofReal_ne_zero.mpr n] <;> ring
  exact ⟨ordinary,shear,shift,size,momentum⟩

#print axioms WindowFlow.actual_weighted_limits
#print axioms physical_metric_trace
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
