import AdS4CFT3.ThermalHairPolarDynamicPhysicalUVRates

/-!
# Strong background amplitude rates needed by real Robin modes

The actual quartic scalar force gives the same weighted
power gain in Q=rV'(phi) as in P=r²phi′. This stronger
background fact is reused in the real Robin normal-error
proof, whose logarithmic perturbation need not have zero
source even on a nonzero logarithmic hairy background.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Real
open scoped Topology

theorem actual_quartic_background_amplitude_rates {R h μ α β:ℝ}
    {φ p b:ℝ→ℝ} (mp:0<μ)
    (force:∀r>R,b r= -(9/4)*φ r+h*(φ r)^3)
    (src:Tendsto (fun r=>scaledValue φ r-α*Real.log (r/μ)) atTop (𝓝 β))
    (normal:Tendsto (scaledNormal φ p) atTop (𝓝 α)):
    Tendsto (fun r=>r^(3/8:ℝ)*(r^2*p r)) atTop (𝓝 0) ∧
    Tendsto (fun r=>r^(3/8:ℝ)*(r*b r)) atTop (𝓝 0):=by
  obtain ⟨V,P⟩:=strong_BF_amplitude_rates mp src normal
  have φr:=scaled_decay_unweighted V
  have φ0:Tendsto φ atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(r*φ r)*r⁻¹) atTop (𝓝 0) by
      simpa only [zero_mul,mul_zero] using φr.mul (tendsto_inv_atTop_zero (𝕜:=ℝ))).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r rp
    field_simp [rp.ne']
  have H:Tendsto (fun r=> -(9/4)+h*(φ r)^2) atTop (𝓝 (-(9/4):ℝ)):=by
    simpa only [zero_pow (by norm_num:2≠0),mul_zero,add_zero] using
      ((φ0.pow 2).const_mul h).const_add (-(9/4):ℝ)
  refine ⟨P,?_⟩
  apply (show Tendsto (fun r=>(r^(3/8:ℝ)*(r*φ r))*(-(9/4)+h*(φ r)^2)) atTop (𝓝 0) by
    simpa only [zero_mul] using V.mul H).congr'
  filter_upwards [eventually_gt_atTop R] with r hr
  rw [force r hr]
  ring

theorem actual_compact_hair_weighted_rates {R h μ α β g l:ℝ}
    {d s Z p b M φ:ℝ→ℝ} (mp:0<μ)
    (force:∀r>R,b r= -(9/4)*φ r+h*(φ r)^3)
    (src:Tendsto (fun r=>scaledValue φ r-α*Real.log (r/μ)) atTop (𝓝 β))
    (normal:Tendsto (scaledNormal φ p) atTop (𝓝 α)):
    let x:=physicalCoordinates d s Z p b M g l
    Tendsto (fun r=>r^(3/8:ℝ)*(x r 3)) atTop (𝓝 0) ∧
    Tendsto (fun r=>r^(3/8:ℝ)*(x r 4)) atTop (𝓝 0):=
  actual_quartic_background_amplitude_rates mp force src normal

#print axioms actual_compact_hair_weighted_rates
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
