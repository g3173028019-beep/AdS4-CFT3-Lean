import AdS4CFT3.ThermalHairPolarDynamicRobinBoundaryEnergy
import AdS4CFT3.ThermalHairPolarDynamicUVBackgroundRates

/-!
# Nonlinear finite-hair correction remains negligible for a Robin logarithmic mode

Even with nonzero perturbative scalar source, the exact bHat
correction is quadratic in the decaying background scalar
amplitudes P,Q. Their stronger physical BF rates absorb the
square of the perturbative logarithmic growth. Hence this
correction makes no additional finite real Robin boundary
energy contribution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex Real
open scoped Topology

theorem background_BF_log_product {μ:ℝ} {P:ℝ→ℝ} (mp:0<μ)
    (H:Tendsto (fun r=>r^(3/8:ℝ)*P r) atTop (𝓝 0)):
    Tendsto (fun r=>P r*Real.log (r/μ)) atTop (𝓝 0):=by
  have p:=shifted_log_small_power mp (show (0:ℝ)<3/8 by norm_num)
  apply (show Tendsto (fun r=>(r^(3/8:ℝ)*P r)*(Real.log (r/μ)/r^(3/8:ℝ))) atTop (𝓝 0) by
    simpa using H.mul p).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  field_simp [(Real.rpow_pos_of_pos rp (3/8:ℝ)).ne']

theorem BF_weighted_value_over_log {μ:ℝ} {α β:ℂ} {Y:ℝ→ℂ}
    (mp:0<μ)
    (trace:Tendsto (fun r=>Y r-(Real.log (r/μ):ℂ)*α) atTop (𝓝 β)):
    Tendsto (fun r=>Y r/(Real.log (r/μ):ℂ)) atTop (𝓝 α):=by
  have L:Tendsto (fun r:ℝ=>Real.log (r/μ)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  have I:Tendsto (fun r:ℝ=>(Real.log (r/μ):ℂ)⁻¹) atTop (𝓝 0):=by
    simpa [Function.comp_def,Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero.comp L)
  apply (show Tendsto (fun r=>(Y r-(Real.log (r/μ):ℂ)*α)*(Real.log (r/μ):ℂ)⁻¹+α)
    atTop (𝓝 α) by simpa using (trace.mul I).add_const α).congr'
  filter_upwards [L.eventually (eventually_ne_atTop (0:ℝ))] with r n
  field_simp [Complex.ofReal_ne_zero.mpr n] <;> ring

theorem nonlinear_Robin_scalar_correction_zero {μ A:ℝ} {a P Q:ℝ→ℝ}
    {α β:ℂ} {Y:ℝ→ℂ} (mp:0<μ) (a0:Tendsto a atTop (𝓝 A))
    (P0:Tendsto (fun r=>r^(3/8:ℝ)*P r) atTop (𝓝 0))
    (Q0:Tendsto (fun r=>r^(3/8:ℝ)*Q r) atTop (𝓝 0))
    (trace:Tendsto (fun r=>Y r-(Real.log (r/μ):ℂ)*α) atTop (𝓝 β)):
    Tendsto (fun r=>a r*P r*(Q r-3*P r)*normSq (Y r)) atTop (𝓝 0):=by
  have p:=background_BF_log_product mp P0
  have q:=background_BF_log_product mp Q0
  have y:=BF_weighted_value_over_log mp trace
  have n:=Complex.continuous_normSq.continuousAt.tendsto.comp y
  have z:Tendsto (fun r=>(Q r-3*P r)*Real.log (r/μ)) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>Q r*Real.log (r/μ)-3*(P r*Real.log (r/μ))) atTop (𝓝 0) by
      simpa using q.sub (p.const_mul 3)).congr'
    filter_upwards with r;ring
  have J:Tendsto (fun r=>a r*(P r*Real.log (r/μ))*((Q r-3*P r)*Real.log (r/μ))*
      normSq (Y r/(Real.log (r/μ):ℂ))) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,mul_zero,zero_mul] using ((a0.mul p).mul z).mul n
  have L:Tendsto (fun r:ℝ=>Real.log (r/μ)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  apply J.congr'
  filter_upwards [L.eventually (eventually_ne_atTop (0:ℝ))] with r h
  rw [Complex.normSq_div,Complex.normSq_ofReal]
  field_simp [h] <;> ring

#print axioms nonlinear_Robin_scalar_correction_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
