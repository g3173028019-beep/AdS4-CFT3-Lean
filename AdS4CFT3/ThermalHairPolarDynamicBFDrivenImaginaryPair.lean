import AdS4CFT3.ThermalHairPolarDynamicRobinComplexFluxUV

/-!
# Driven BF mode: signed complex boundary Wronskian

For arbitrary source α and response β, the divergent
logarithm is purely real in the scalar canonical pair.
The surviving imaginary term is exactly Im(conj β α).
This is the signed Dirichlet-to-Neumann map identity,
of which the real Robin condition is a special case.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set Complex ComplexConjugate
open scoped Topology

theorem driven_BF_imaginary_pair_limit {μ:ℝ} {Y N:ℝ→ℂ} {α β:ℂ}
    (mp:0<μ)
    (V:Tendsto (fun r=>Y r-(Real.log (r/μ):ℂ)*α) atTop (𝓝 β))
    (D:Tendsto (fun r=>(Real.log (r/μ):ℂ)*(N r-α)) atTop (𝓝 0)):
    Tendsto (fun r=>(conj (Y r)*N r).im) atTop (𝓝 (conj β*α).im):=by
  let L:=fun r=>Real.log (r/μ)
  let A:=fun r=>Y r-(L r:ℂ)*α
  have Lt:Tendsto L atTop atTop:=Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  have Ll:Tendsto (fun r=>(L r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,Complex.ofReal_inv,Complex.ofReal_zero] using real_tendsto_asComplex
      (tendsto_inv_atTop_zero.comp Lt)
  have n0:Tendsto (fun r=>N r-α) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(L r:ℂ)*(N r-α)*(L r:ℂ)⁻¹) atTop (𝓝 0) by
      simpa only [mul_zero] using D.mul Ll).congr'
    filter_upwards [Lt.eventually (eventually_ne_atTop (0:ℝ))] with r h
    field_simp [Complex.ofReal_ne_zero.mpr h]
  have n:Tendsto N atTop (𝓝 α):=by
    apply (show Tendsto (fun r=>N r-α+α) atTop (𝓝 α) by
      simpa only [zero_add] using n0.add_const α).congr'
    filter_upwards with r;ring
  have a:=((Complex.continuous_conj.continuousAt.tendsto.comp V).mul n)
  have B:Tendsto (fun r=>conj α*((L r:ℂ)*(N r-α))) atTop (𝓝 0):=by
    simpa only [mul_zero] using D.const_mul (conj α)
  have C:Tendsto (fun r=>conj (A r)*N r+conj α*((L r:ℂ)*(N r-α))) atTop (𝓝 (conj β*α)):=by
    simpa only [Function.comp_apply,add_zero] using a.add B
  apply (show Tendsto (fun r=>(conj (A r)*N r+conj α*((L r:ℂ)*(N r-α))).im)
      atTop (𝓝 (conj β*α).im) from Complex.continuous_im.continuousAt.tendsto.comp C).congr'
  filter_upwards with r
  unfold A
  rw [map_sub,map_mul,Complex.conj_ofReal]
  simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.mul_re,
    Complex.ofReal_im,Complex.ofReal_re,Complex.conj_im,Complex.conj_re,Complex.sub_re,Complex.sub_im]
  ring

theorem unit_source_BF_imaginary_limit {μ:ℝ} {Y N:ℝ→ℂ} {β:ℂ}
    (mp:0<μ)
    (V:Tendsto (fun r=>Y r-(Real.log (r/μ):ℂ)) atTop (𝓝 β))
    (D:Tendsto (fun r=>(Real.log (r/μ):ℂ)*(N r-1)) atTop (𝓝 0)):
    Tendsto (fun r=>(conj (Y r)*N r).im) atTop (𝓝 (-β.im)):=by
  simpa only [mul_one,Complex.conj_im] using driven_BF_imaginary_pair_limit mp
    (α:=1) (by simpa only [mul_one] using V) D

#print axioms driven_BF_imaginary_pair_limit
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
