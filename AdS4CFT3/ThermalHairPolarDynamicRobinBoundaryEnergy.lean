import Mathlib

/-!
# Exact real Robin energy cancellation at the saturated BF boundary

The scalar trace has a logarithmic source alpha and finite part
beta=kappa alpha. The additional running shift replaces the
bare scalar weighted normal by its deviation from Y/(log+kappa).
This yields zero real boundary energy from strong BF trace
convergence; merely requiring the normal to tend to alpha
without its logarithmic rate is not enough.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set Complex ComplexConjugate
open scoped Topology

theorem real_robin_BF_boundary_pair_zero {κ:ℝ} {log:ℝ→ℝ} {Y N:ℝ→ℂ} {α:ℂ}
    (L:Tendsto log atTop atTop)
    (V:Tendsto (fun r=>Y r-(log r:ℂ)*α) atTop (𝓝 ((κ:ℂ)*α)))
    (D:Tendsto (fun r=>(log r:ℂ)*(N r-α)) atTop (𝓝 0)):
    Tendsto (fun r=>(conj (Y r)*(N r-Y r/((log r+κ:ℝ):ℂ))).re) atTop (𝓝 0):=by
  let ell:=fun r=>log r+κ
  have el:Tendsto ell atTop atTop:=tendsto_atTop_add_const_right atTop κ L
  have e0:Tendsto (fun r:ℝ=>((ell r:ℝ):ℂ)⁻¹) atTop (𝓝 0):=by
    simpa [Function.comp_def,Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero.comp el)
  have l0:Tendsto (fun r:ℝ=>((log r:ℝ):ℂ)⁻¹) atTop (𝓝 0):=by
    simpa [Function.comp_def,Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero.comp L)
  have v0:Tendsto (fun r=>Y r-(ell r:ℂ)*α) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>Y r-(log r:ℂ)*α-(κ:ℂ)*α) atTop (𝓝 0) by
      simpa using V.sub_const ((κ:ℂ)*α)).congr'
    filter_upwards with r
    dsimp [ell];push_cast;ring
  have N0:Tendsto (fun r=>N r-α) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(log r:ℂ)*(N r-α)*(log r:ℂ)⁻¹) atTop (𝓝 0) by
      simpa using D.mul l0).congr'
    filter_upwards [L.eventually (eventually_ne_atTop (0:ℝ))] with r h
    field_simp [Complex.ofReal_ne_zero.mpr h]
  have DD:Tendsto (fun r=>(ell r:ℂ)*(N r-α)) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(log r:ℂ)*(N r-α)+(κ:ℂ)*(N r-α)) atTop (𝓝 0) by
      simpa using D.add (N0.const_mul (κ:ℂ))).congr'
    filter_upwards with r;dsimp [ell];push_cast;ring
  have ydiv:Tendsto (fun r=>Y r/(ell r:ℂ)) atTop (𝓝 α):=by
    apply (show Tendsto (fun r=>(Y r-(ell r:ℂ)*α)*(ell r:ℂ)⁻¹+α) atTop (𝓝 α) by
      simpa using (v0.mul e0).add_const α).congr'
    filter_upwards [el.eventually (eventually_ne_atTop (0:ℝ))] with r h
    field_simp [Complex.ofReal_ne_zero.mpr h] <;> ring
  have J:=DD.sub v0
  have K:=((Complex.continuous_conj.continuousAt.tendsto.comp ydiv).mul J)
  apply (show Tendsto (fun r=>(conj (Y r/(ell r:ℂ))*
      ((ell r:ℂ)*(N r-α)-(Y r-(ell r:ℂ)*α))).re) atTop (𝓝 0) by
      simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp K).congr'
  filter_upwards [el.eventually (eventually_ne_atTop (0:ℝ))] with r h
  change (conj (Y r/(ell r:ℂ))*((ell r:ℂ)*(N r-α)-(Y r-(ell r:ℂ)*α))).re=
    (conj (Y r)*(N r-Y r/(ell r:ℂ))).re
  apply congrArg Complex.re
  rw [map_div₀,Complex.conj_ofReal]
  field_simp [Complex.ofReal_ne_zero.mpr h] <;> ring

theorem shifted_robin_real_energy_zero {κ:ℝ} {log F:ℝ→ℝ} {Y N:ℝ→ℂ}
    {α:ℂ} {f0 g:ℝ}
    (L:Tendsto log atTop atTop)
    (V:Tendsto (fun r=>Y r-(log r:ℂ)*α) atTop (𝓝 ((κ:ℂ)*α)))
    (D:Tendsto (fun r=>(log r:ℂ)*(N r-α)) atTop (𝓝 0))
    (F0:Tendsto F atTop (𝓝 f0)):
    Tendsto (fun r=>2*g*F r*(conj (Y r)*(N r-Y r/((log r+κ:ℝ):ℂ))).re) atTop (𝓝 0):=by
  simpa using (F0.const_mul (2*g)).mul (real_robin_BF_boundary_pair_zero L V D)

#print axioms real_robin_BF_boundary_pair_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
