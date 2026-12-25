import AdS4CFT3.ThermalHairPolarDynamicRobinScaledNormal
import AdS4CFT3.ThermalHairPolarDynamicPhysicalUVRates

/-!
# Physical BF trace of the invariant scalar coordinate for a Robin mode

The true scalar master coordinate W differs from the raw scalar
V by the metric area correction r p C. With the physical
normalizable metric area trace rC and BF background P=r²p,
the difference at BF weight is P*(rC)/sqrt(r). It therefore
vanishes even after multiplication by log(r/mu), preserving
the source, finite response and the required strong normal
flux rate of the real Robin mode.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex Real
open scoped Topology

def reducedBFValue (r:ℝ) (u:Quad):ℂ:=(realBFWeight r:ℂ)*u.scalar

theorem raw_reduced_BF_difference (q:Data) (r:ℝ) (u:Quad) (rp:0<r):
    rawBFValue q r u-reducedBFValue r u=
      (q.P:ℂ)*((r:ℂ)*u.area)*(Real.sqrt r:ℂ)⁻¹:=by
  unfold rawBFValue reducedBFValue originalP realBFWeight
  push_cast
  have h:((Real.sqrt r:ℝ):ℂ)^2=(r:ℂ):=by exact_mod_cast Real.sq_sqrt rp.le
  field_simp [Complex.ofReal_ne_zero.mpr rp.ne',
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos rp).ne']
  linear_combination ((q.P:ℂ)*u.area)*h

theorem reduced_BF_metric_difference_log_zero {g l μ:ℝ} {x:ℝ → Coordinates} {u:ℝ→Quad}
    {C0:ℂ} (mp:0<μ) (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (area:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).area) atTop (𝓝 C0)):
    Tendsto (fun r=>(Real.log (r/μ):ℂ)*
      (rawBFValue (fromCoordinates g l (x r)) r (u r)-reducedBFValue r (u r))) atTop (𝓝 0):=by
  have p:Tendsto (fun r=>x r 3) atTop (𝓝 0):=by
    simpa [uvOrigin] using (tendsto_pi_nhds.mp X) 3
  have P:Tendsto (fun r=>(x r 3:ℂ)) atTop (𝓝 0):=
    (Complex.continuous_ofReal.tendsto (0:ℝ)).comp p
  have j:=shifted_log_small_power mp (show (0:ℝ)<1/2 by norm_num)
  have root:Tendsto (fun r=>(Real.log (r/μ):ℂ)*(Real.sqrt r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa [Function.comp_def,Complex.ofReal_div,Real.sqrt_eq_rpow,div_eq_mul_inv] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp j
  apply (show Tendsto (fun r=>(x r 3:ℂ)*((r:ℂ)*(u r).area)*
      ((Real.log (r/μ):ℂ)*(Real.sqrt r:ℂ)⁻¹)) atTop (𝓝 0) by
      simpa only [zero_mul] using (P.mul area).mul root).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
  rw [raw_reduced_BF_difference (fromCoordinates g l (x r)) r (u r) rp]
  change _=(Real.log (r/μ):ℂ)*((x r 3:ℂ)*((r:ℂ)*(u r).area)*(Real.sqrt r:ℂ)⁻¹)
  ring

theorem reduced_BF_metric_difference_zero {g l μ:ℝ} {x:ℝ → Coordinates} {u:ℝ→Quad}
    {C0:ℂ} (mp:0<μ) (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (area:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).area) atTop (𝓝 C0)):
    Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (u r)-reducedBFValue r (u r))
      atTop (𝓝 0):=by
  have L:Tendsto (fun r=>Real.log (r/μ)) atTop atTop:=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  have I:Tendsto (fun r=>(Real.log (r/μ):ℂ)⁻¹) atTop (𝓝 0):=by
    simpa [Function.comp_def,Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero.comp L)
  have j:=reduced_BF_metric_difference_log_zero (g:=g) mp X area
  apply (show Tendsto (fun r=>(Real.log (r/μ):ℂ)*
      (rawBFValue (fromCoordinates g l (x r)) r (u r)-reducedBFValue r (u r))*
      (Real.log (r/μ):ℂ)⁻¹) atTop (𝓝 0) by simpa using j.mul I).congr'
  filter_upwards [L.eventually (eventually_ne_atTop (0:ℝ))] with r h
  field_simp [Complex.ofReal_ne_zero.mpr h]

theorem reduced_BF_Robin_trace {g l μ:ℝ} {α β C0:ℂ} {x:ℝ → Coordinates}
    {u:ℝ→Quad} (mp:0<μ) (X:Tendsto x atTop (𝓝 (uvOrigin l)))
    (area:Tendsto (fun r:ℝ=>(r:ℂ)*(u r).area) atTop (𝓝 C0))
    (trace:Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (u r)-
      (Real.log (r/μ):ℂ)*α) atTop (𝓝 β)):
    Tendsto (fun r=>reducedBFValue r (u r)-(Real.log (r/μ):ℂ)*α) atTop (𝓝 β):=by
  have d:=reduced_BF_metric_difference_zero (g:=g) mp X area
  apply (show Tendsto (fun r=>rawBFValue (fromCoordinates g l (x r)) r (u r)-
    (Real.log (r/μ):ℂ)*α-
    (rawBFValue (fromCoordinates g l (x r)) r (u r)-reducedBFValue r (u r)))
    atTop (𝓝 β) by simpa only [sub_zero] using trace.sub d).congr'
  filter_upwards with r;ring

#print axioms reduced_BF_metric_difference_log_zero
#print axioms reduced_BF_Robin_trace
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
