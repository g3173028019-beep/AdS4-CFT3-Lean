import AdS4CFT3.ThermalHairPolarDynamicRobinGravMomentum
import AdS4CFT3.ThermalHairPolarDynamicRobinNormalErrorLimit
import AdS4CFT3.ThermalHairPolarDynamicRobinReducedTrace

/-!
# Actual raw metric, scalar, and normal decay at a real BF Robin end

The nonzero logarithmic scalar source does not prevent the
raw configuration/normal decay needed for the physical
gravitation Darboux momentum. The normalizable metric area
trace and the physical BF weight give exactly the factors
log(r/mu)/sqrt(r) in both rW and Pnormal/r².
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex Real
open scoped Topology

theorem physical_robin_raw_decay {g l μ:ℝ} {x:ℝ → Coordinates} {u:ℝ→Quad}
    {α β C0:ℂ} (mp:0<μ) (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (src:Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (u r)-
      (Real.log (r/μ):ℂ)*α) atTop (𝓝 β))
    (normal:Tendsto (fun r=>(Real.log (r/μ):ℂ)*
      (rawBFNormal (fromCoordinates g l (x r)) r (u r)-α)) atTop (𝓝 0))
    (area:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).area) atTop (𝓝 C0)):
    Tendsto (fun r=>(u r).area) atTop (𝓝 0) ∧
    Tendsto (fun r:ℝ=>(r:ℂ)*(u r).scalar) atTop (𝓝 0) ∧
    Tendsto (fun r:ℝ=>(u r).normal/(r:ℂ)^2) atTop (𝓝 0):=by
  let q:=fun r=>fromCoordinates g l (x r)
  let Y:=fun r=>rawBFValue (q r) r (u r)
  let N:=fun r=>rawBFNormal (q r) r (u r)
  have L:Tendsto (fun r=>Real.log (r/μ)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  have root:Tendsto (fun r=>(Real.log (r/μ):ℂ)*(Real.sqrt r:ℂ)⁻¹) atTop (𝓝 0):=by
    have k:=real_tendsto_asComplex (shifted_log_small_power mp (show (0:ℝ)<1/2 by norm_num))
    apply k.congr'
    filter_upwards with r
    rw [Real.sqrt_eq_rpow,Complex.ofReal_div,div_eq_mul_inv]
  have invR:Tendsto (fun r:ℝ=>(r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa [Complex.ofReal_inv,Function.comp_def] using real_tendsto_asComplex
      (tendsto_inv_atTop_zero (𝕜:=ℝ))
  have C:Tendsto (fun r=>(u r).area) atTop (𝓝 0):=by
    apply (show Tendsto (fun r:ℝ=>(r:ℂ)*(u r).area*(r:ℂ)⁻¹) atTop (𝓝 0) by
      simpa only [mul_zero] using area.mul invR).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    field_simp [Complex.ofReal_ne_zero.mpr rp.ne']
  have red:=reduced_BF_Robin_trace mp X area src
  have yred:=BF_weighted_value_over_log mp red
  have W:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).scalar) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(Real.log (r/μ):ℂ)*(Real.sqrt r:ℂ)⁻¹*
      (reducedBFValue r (u r)/(Real.log (r/μ):ℂ))) atTop (𝓝 0) by
      simpa only [zero_mul] using root.mul yred).congr'
    filter_upwards [L.eventually (eventually_ne_atTop (0:ℝ)),eventually_gt_atTop (0:ℝ)] with r h rp
    unfold reducedBFValue realBFWeight
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr h,Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos rp).ne']
  have ylog:=BF_weighted_value_over_log mp src
  have nlog:=normal_trace_over_log mp normal
  have mix:Tendsto (fun r=>N r/(Real.log (r/μ):ℂ)-(3/2)*Y r/(Real.log (r/μ):ℂ))
      atTop (𝓝 (-(3/2)*α)):=by
    apply (show Tendsto (fun r=>N r/(Real.log (r/μ):ℂ)-(3/2)*(Y r/(Real.log (r/μ):ℂ))) atTop
      (𝓝 (-(3/2)*α)) by simpa only [zero_sub,neg_mul] using nlog.sub (ylog.const_mul (3/2:ℂ))).congr'
    filter_upwards with r;ring
  have F0:Tendsto (fun r=>(q r).F) atTop (𝓝 1):=by
    simpa [q,fromCoordinates,uvOrigin] using (tendsto_pi_nhds.mp X) 1
  have f0:=real_tendsto_asComplex F0
  have P:Tendsto (fun r:ℝ=>(u r).normal/(r:ℂ)^2) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(q r).F*((Real.log (r/μ):ℂ)*(Real.sqrt r:ℂ)⁻¹)*
      (N r/(Real.log (r/μ):ℂ)-(3/2)*Y r/(Real.log (r/μ):ℂ))) atTop (𝓝 0) by
      simpa only [Complex.ofReal_one,one_mul,zero_mul,mul_zero] using (f0.mul root).mul mix).congr'
    filter_upwards [F0.eventually (Ioi_mem_nhds (by norm_num:(0:ℝ)<1)),
      L.eventually (eventually_ne_atTop (0:ℝ)),eventually_gt_atTop (0:ℝ)]
      with r f h rp
    have n:=original_BF_normal_scale (q r) (u r) rp f
    have e:((Real.sqrt r:ℝ):ℂ)^2=(r:ℂ):=by exact_mod_cast Real.sq_sqrt rp.le
    calc
      _=(q r).F*(Real.sqrt r:ℂ)⁻¹*(N r-(3/2)*Y r):=by
        field_simp [Complex.ofReal_ne_zero.mpr h,Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos rp).ne'] <;> ring
      _=(Real.sqrt r:ℂ)⁻¹*((u r).normal/(realBFWeight r:ℂ)):=by rw [n];ring
      _=(u r).normal/(r:ℂ)^2:=by
        unfold realBFWeight
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr rp.ne',Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos rp).ne']
        rw [e];ring
  exact ⟨C,W,P⟩

theorem original_robin_grav_momentum_from_physical_trace {g l μ:ℝ} {x:ℝ → Coordinates}
    {u:ℝ→Quad} {α β C0 X0 z:ℂ}
    (gn:g≠0) (ln:l≠0) (l2:l+2≠0) (mp:0<μ)
    (H:Tendsto x atTop (𝓝 (uvOrigin l)))
    (rho:∀ᶠ r in atTop,x r 5=(r⁻¹)^2)
    (src:Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (u r)-
      (Real.log (r/μ):ℂ)*α) atTop (𝓝 β))
    (normal:Tendsto (fun r=>(Real.log (r/μ):ℂ)*
      (rawBFNormal (fromCoordinates g l (x r)) r (u r)-α)) atTop (𝓝 0))
    (area:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).area) atTop (𝓝 C0))
    (grav:Tendsto (fun r=>(u r).grav) atTop (𝓝 X0)):
    Tendsto (fun r=>originalRobinGravMomentum (fromCoordinates g l (x r)) r z (u r))
      atTop (𝓝 0):=by
  obtain ⟨C,W,N⟩:=physical_robin_raw_decay mp H src normal area
  exact original_robin_grav_momentum_zero gn ln l2 H rho C W N grav

#print axioms original_robin_grav_momentum_from_physical_trace
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
