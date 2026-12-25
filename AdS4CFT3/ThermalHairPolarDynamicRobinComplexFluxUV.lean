import AdS4CFT3.ThermalHairPolarDynamicRobinNormalErrorLimit

/-!
# Complex Robin flux cancellation, beyond real pair energy

For a real Robin boundary condition, the BF scalar
contribution to the full complex Darboux pair tends to
zero. This strengthens the real-energy endpoint and is
needed to exclude off-axis growing frequencies through
the imaginary canonical Wronskian. It does not yet
supply the original gravitational flux endpoint.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set Complex ComplexConjugate
open scoped Topology

theorem complex_robin_BF_pair_zero {μ κ:ℝ} {Y N:ℝ→ℂ} {α:ℂ}
    (mp:0<μ)
    (V:Tendsto (fun r=>Y r-(Real.log (r/μ):ℂ)*α) atTop (𝓝 ((κ:ℂ)*α)))
    (D:Tendsto (fun r=>(Real.log (r/μ):ℂ)*(N r-α)) atTop (𝓝 0)):
    Tendsto (fun r=>conj (Y r)*(N r-Y r/((Real.log (r/μ)+κ:ℝ):ℂ))) atTop (𝓝 0):=by
  let L:=fun r=>Real.log (r/μ)
  let E:=fun r=>L r+κ
  have Ltop:Tendsto L atTop atTop:=Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const mp)
  have Et:Tendsto E atTop atTop:=tendsto_atTop_add_const_right atTop κ Ltop
  have El:Tendsto (fun r=>(E r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,Complex.ofReal_inv,Complex.ofReal_zero] using real_tendsto_asComplex
      (tendsto_inv_atTop_zero.comp Et)
  have Ll:Tendsto (fun r=>(L r:ℂ)⁻¹) atTop (𝓝 0):=by
    simpa only [Function.comp_apply,Complex.ofReal_inv,Complex.ofReal_zero] using real_tendsto_asComplex
      (tendsto_inv_atTop_zero.comp Ltop)
  have n0:Tendsto (fun r=>N r-α) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(L r:ℂ)*(N r-α)*(L r:ℂ)⁻¹) atTop (𝓝 0) by
      simpa only [mul_zero] using D.mul Ll).congr'
    filter_upwards [Ltop.eventually (eventually_ne_atTop (0:ℝ))] with r h
    field_simp [Complex.ofReal_ne_zero.mpr h]
  have DD:Tendsto (fun r=>(E r:ℂ)*(N r-α)) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>(L r:ℂ)*(N r-α)+(κ:ℂ)*(N r-α)) atTop (𝓝 0) by
      simpa only [mul_zero,add_zero] using D.add (n0.const_mul (κ:ℂ))).congr'
    filter_upwards with r;dsimp [E];push_cast;ring
  have Vy:Tendsto (fun r=>Y r-(E r:ℂ)*α) atTop (𝓝 0):=by
    apply (show Tendsto (fun r=>Y r-(L r:ℂ)*α-(κ:ℂ)*α) atTop (𝓝 0) by
      simpa only [sub_self] using V.sub_const ((κ:ℂ)*α)).congr'
    filter_upwards with r;dsimp [E];push_cast;ring
  have y:Tendsto (fun r=>Y r/(E r:ℂ)) atTop (𝓝 α):=by
    apply (show Tendsto (fun r=>(Y r-(E r:ℂ)*α)*(E r:ℂ)⁻¹+α) atTop (𝓝 α) by
      simpa only [zero_mul,zero_add] using (Vy.mul El).add_const α).congr'
    filter_upwards [Et.eventually (eventually_ne_atTop (0:ℝ))] with r h
    field_simp [Complex.ofReal_ne_zero.mpr h] <;> ring
  have J:=((Complex.continuous_conj.continuousAt.tendsto.comp y).mul (DD.sub Vy))
  apply (show Tendsto (fun r=>conj (Y r/(E r:ℂ))*((E r:ℂ)*(N r-α)-(Y r-(E r:ℂ)*α))) atTop (𝓝 0) by
    simpa only [Function.comp_apply,sub_self,mul_zero] using J).congr'
  filter_upwards [Et.eventually (eventually_ne_atTop (0:ℝ))] with r h
  change _=conj (Y r)*(N r-Y r/(E r:ℂ))
  rw [map_div₀,Complex.conj_ofReal]
  field_simp [Complex.ofReal_ne_zero.mpr h] <;> ring

#print axioms complex_robin_BF_pair_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
