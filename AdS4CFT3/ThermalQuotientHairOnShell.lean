import AdS4CFT3.ThermalQuotientHairMassUV
/-! Free energy of an actual isothermal, regular, fully nonlinear
Einstein–KG solution, compared with the bald saddle at its own measured
Robin coupling. Its mass and entropy are evaluated separately. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

lemma qHairN_limit (g γ:ℝ):Tendsto (fun a:ℝ=>qHairNS g γ (a^2)) (𝓝[≠]0) (𝓝 (γ*((-(qTemperatureCoeff γ)/2)*qShapeOverlap+g/4*qQuarticOverlap+γ/4*qGravityOverlap))):=by
  have S:Tendsto (fun s=>(qHairState g γ s).2) (𝓝 0) (𝓝 (qBaseY g γ).2):=continuous_snd.continuousAt.tendsto.comp (isothermal_integral_limit g γ)
  have H:=qEvUV.continuous.continuousAt.tendsto.comp (S.comp qSquare_value)
  rw[qLeading_mass] at H;exact H
theorem exact_critical_free_energy (μ g:ℝ){γ:ℝ}(Y:0<γ):Tendsto (fun a:ℝ=>qHairFree μ (qCritical μ) g γ a/a^4) (𝓝[≠]0) (𝓝 (qCanonicalQuartic g γ/4)):=by
  let R:=qHairR g γ;have L:=(qHairR_limit g γ).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have H:=((((qHairR_tangent g γ).pow 2).mul (L.add_const 1)).div_const (2*γ)).add ((L.pow 3).mul (((qHairN_limit g γ).div_const γ).add ((qHairLog_tangent g γ).div_const 2)))
  have K:(-(qTemperatureCoeff γ)/4)^2*(1+1)/(2*γ)+(1:ℝ)^3*((γ*((-(qTemperatureCoeff γ)/2)*qShapeOverlap+g/4*qQuarticOverlap+γ/4*qGravityOverlap))/γ+(-(qTemperatureCoeff γ)/4)/2)=qCanonicalQuartic g γ/4:=by rw[shape_temperature_reciprocity,qCanonicalQuartic];field_simp[Y.ne'] <;> ring
  rw[←K];apply H.congr';filter_upwards[self_mem_nhdsWithin] with a X;have P:a≠0:=X
  change ((R a-1)/a^2)^2*(R a+1)/(2*γ)+(R a)^3*(qHairNS g γ (a^2)/γ+(Real.log (R a)/a^2)/2)=_
  unfold qHairFree;dsimp only;rw[qVacOffset_sq];change _=(((R a-1)^2*(R a+1)/2)/γ+(R a)^3*(a^4*qHairNS g γ (a^2)/γ+(qCritical μ-qCritical μ+Real.log (R a))*a^2/2))/a^4
  field_simp[P,Y.ne'] <;> ring
theorem exact_on_shell_free_energy (μ g:ℝ){γ:ℝ}(Y:0<γ):Tendsto (fun a:ℝ=>qHairFree μ (qHairRobinS μ g γ (a^2)) g γ a/a^4) (𝓝[≠]0) (𝓝 (-(qCanonicalQuartic g γ)/4)):=by
  have A:=qSqTangent (exact_robin_strict_jet μ g γ).hasDerivAt;rw[qHairRobinS_zero] at A
  have L:=(qHairR_limit g γ).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  have H:=(exact_critical_free_energy μ g Y).add (((L.pow 3).mul A).div_const 2)
  apply (show Tendsto (fun a:ℝ=>qHairFree μ (qCritical μ) g γ a/a^4+qHairR g γ a^3*((qHairRobinS μ g γ (a^2)-qCritical μ)/a^2)/2) (𝓝[≠]0) (𝓝 (-(qCanonicalQuartic g γ)/4)) by convert H using 1 <;> first|rfl|ring_nf).congr'
  filter_upwards[self_mem_nhdsWithin] with a X;have N:a≠0:=X;unfold qHairFree;field_simp[N,Y.ne'] <;> ring
theorem lower_free_energy_actual_hair {g γ:ℝ}(G:0≤g)(Y:0<γ)(μ:ℝ):∀ᶠ a:ℝ in 𝓝[≠]0,qHairFree μ (qHairRobinS μ g γ (a^2)) g γ a<0:=by
  have B:=(exact_on_shell_free_energy μ g Y).eventually (Iio_mem_nhds (show -(qCanonicalQuartic g γ)/4<0 by linarith[qCanonicalQuartic_pos G Y]))
  filter_upwards[B,self_mem_nhdsWithin] with a A N;have P:0<a^4:=lt_of_le_of_ne (by positivity) (Ne.symm (pow_ne_zero 4 (show a≠0 from N)))
  simpa using (div_lt_iff₀ P).mp (show _/a^4<0 from A)
#print axioms exact_on_shell_free_energy
#print axioms lower_free_energy_actual_hair
end
end AdS4CFT3.Scalar.Thermal
