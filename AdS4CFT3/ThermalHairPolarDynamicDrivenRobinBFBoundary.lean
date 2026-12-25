import AdS4CFT3.ThermalHairPolarDynamicRobinBoundaryEnergy

/-!
# Arbitrary driven BF real Robin energy: exact κ−χ boundary term

With strong BF source α and finite part β, the real
S-deformed Robin pair is not generally zero. Its
limit is Re(conj α·(κ α−β)). The usual source-free
Robin cancellation is the special case β=κ α.
This nonzero physical boundary term will turn the
true high-growth S-deformation into a bound on the
actual driven scalar Weyl response itself.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set Complex ComplexConjugate
open scoped Topology

theorem real_driven_robin_BF_pair_limit {κ:ℝ} {log:ℝ→ℝ} {Y N:ℝ→ℂ} {α β:ℂ}
    (L:Tendsto log atTop atTop)
    (V:Tendsto (fun r=>Y r-(log r:ℂ)*α) atTop (𝓝 β))
    (D:Tendsto (fun r=>(log r:ℂ)*(N r-α)) atTop (𝓝 0)):
    Tendsto (fun r=>(conj (Y r)*(N r-Y r/((log r+κ:ℝ):ℂ))).re)
      atTop (𝓝 (conj α*((κ:ℂ)*α-β)).re):=by
  let ell:=fun r=>log r+κ
  have el:Tendsto ell atTop atTop:=tendsto_atTop_add_const_right atTop κ L
  have e0:Tendsto (fun r:ℝ=>((ell r:ℝ):ℂ)⁻¹) atTop (𝓝 0):=by
    simpa [Function.comp_def,Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero.comp el)
  have l0:Tendsto (fun r:ℝ=>((log r:ℝ):ℂ)⁻¹) atTop (𝓝 0):=by
    simpa [Function.comp_def,Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).comp (tendsto_inv_atTop_zero.comp L)
  have v0:Tendsto (fun r=>Y r-(ell r:ℂ)*α) atTop (𝓝 (β-(κ:ℂ)*α)):=by
    apply (V.sub_const ((κ:ℂ)*α)).congr'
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
  have J:Tendsto (fun r=>(ell r:ℂ)*(N r-α)-(Y r-(ell r:ℂ)*α))
      atTop (𝓝 ((κ:ℂ)*α-β)):=by
    have H:=DD.sub v0
    convert H using 1 <;> ring
  have K:=((Complex.continuous_conj.continuousAt.tendsto.comp ydiv).mul J)
  apply (show Tendsto (fun r=>(conj (Y r/(ell r:ℂ))*
      ((ell r:ℂ)*(N r-α)-(Y r-(ell r:ℂ)*α))).re) atTop (𝓝 (conj α*((κ:ℂ)*α-β)).re) by
      simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp K).congr'
  filter_upwards [el.eventually (eventually_ne_atTop (0:ℝ))] with r h
  change (conj (Y r/(ell r:ℂ))*((ell r:ℂ)*(N r-α)-(Y r-(ell r:ℂ)*α))).re=
    (conj (Y r)*(N r-Y r/(ell r:ℂ))).re
  apply congrArg Complex.re
  rw [map_div₀,Complex.conj_ofReal]
  field_simp [Complex.ofReal_ne_zero.mpr h] <;> ring

theorem shifted_driven_robin_real_energy_limit {κ:ℝ} {log F:ℝ→ℝ} {Y N:ℝ→ℂ}
    {α β:ℂ} {f0 g:ℝ}
    (L:Tendsto log atTop atTop)
    (V:Tendsto (fun r=>Y r-(log r:ℂ)*α) atTop (𝓝 β))
    (D:Tendsto (fun r=>(log r:ℂ)*(N r-α)) atTop (𝓝 0))
    (F0:Tendsto F atTop (𝓝 f0)):
    Tendsto (fun r=>2*g*F r*(conj (Y r)*(N r-Y r/((log r+κ:ℝ):ℂ))).re)
      atTop (𝓝 (2*g*f0*(conj α*((κ:ℂ)*α-β)).re)):=
  (F0.const_mul (2*g)).mul (real_driven_robin_BF_pair_limit L V D)

#print axioms real_driven_robin_BF_pair_limit
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
