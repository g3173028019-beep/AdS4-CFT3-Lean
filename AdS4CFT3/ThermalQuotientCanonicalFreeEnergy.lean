import AdS4CFT3.ThermalQuotientEnergyReading

/-! Independent quartic canonical free-energy test from the renormalized
gravitational mass, horizon entropy and mixed boundary energy, not an
integral postulated from the scalar response. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology
noncomputable section

def qCanonicalQuartic (g γ:ℝ):ℝ:=g*qQuarticOverlap+γ*(qGravityOverlap-(1+4*qShapeOverlap)^2/4)
lemma qCanonicalQuartic_pos {g γ:ℝ}(G:0≤g)(Y:0<γ):0<qCanonicalQuartic g γ:=by
  have H:=qStatic_pos zero_lt_one;have S:0<qGravityOverlap-(1+4*qShapeOverlap)^2/4:=lt_of_lt_of_le (by positivity) canonical_gravity_gap
  exact add_pos_of_nonneg_of_pos (mul_nonneg G qQuartic_positive.le) (mul_pos Y S)

theorem critical_canonical_free_energy (μ g:ℝ){γ:ℝ}(Y:0<γ):
    Tendsto (fun a:ℝ=>qMixedFree μ (qCritical μ) g γ a/a^4) (𝓝[≠]0) (𝓝 (qCanonicalQuartic g γ/4)):=by
  let R:=fun a:ℝ=>qCanR g γ (a^2);let m:=fun a:ℝ=>qRenMass g γ (qShapeShift (R a)) (qCanRatio g γ a) (qCanScaledD g γ a)
  have A:Tendsto (fun a:ℝ=>(R a-1)/a^2) (𝓝[≠]0) (𝓝 (-(qTemperatureCoeff γ)/4)):=by simpa[R,qCanR_zero] using qSqTangent (canonical_radius_jet g γ)
  have H:=((((A.pow 2).mul ((qR_value g γ).add_const 1)).div_const (2*γ))).add (((qR_value g γ).pow 3).mul (((qCanonical_mass_quartic g γ).div_const γ).add ((qLogR_ratio g γ).div_const 2)))
  have K:(-(qTemperatureCoeff γ)/4)^2*(1+1)/(2*γ)+(1:ℝ)^3*((γ*((-(qTemperatureCoeff γ)/2)*qShapeOverlap+g/4*qQuarticOverlap+γ/4*qGravityOverlap))/γ+(-(qTemperatureCoeff γ)/4)/2)=qCanonicalQuartic g γ/4:=by
    rw[shape_temperature_reciprocity,qCanonicalQuartic];field_simp[Y.ne'] <;> ring
  rw[←K]
  apply H.congr';filter_upwards[self_mem_nhdsWithin] with a N;have X:a≠0:=N
  change ((R a-1)/a^2)^2*(R a+1)/(2*γ)+(R a)^3*((m a/a^4)/γ+(Real.log (R a)/a^2)/2)=_
  unfold qMixedFree;change _=(qVacOffset (R a)/γ+R a^3*(m a/γ+(qCritical μ-qCritical μ+Real.log (R a))*a^2/2))/a^4
  rw[qVacOffset_sq];field_simp[X,Y.ne'] <;> ring

lemma qCanRobin_zero (μ g γ:ℝ):qCanRobin μ g γ 0=qCritical μ:=by simp[qCanRobin,qCanR_zero,qCritical]
lemma qRobin_shift (μ g γ:ℝ):Tendsto (fun a:ℝ=>(qCanRobin μ g γ (a^2)-qCritical μ)/a^2) (𝓝[≠]0) (𝓝 (-(qCanonicalQuartic g γ))):=by
  have H:=qSqTangent (canonical_robin_jet μ g γ);rw[qCanRobin_zero] at H
  convert H using 1;unfold qCanonicalQuartic;ring_nf
theorem robin_matched_canonical_free_energy (μ g:ℝ){γ:ℝ}(Y:0<γ):
    Tendsto (fun a:ℝ=>qMixedFree μ (qCanRobin μ g γ (a^2)) g γ a/a^4) (𝓝[≠]0) (𝓝 (-(qCanonicalQuartic g γ)/4)):=by
  have H:=(critical_canonical_free_energy μ g Y).add ((((qR_value g γ).pow 3).mul (qRobin_shift μ g γ)).div_const 2)
  apply (show Tendsto (fun a:ℝ=>qMixedFree μ (qCritical μ) g γ a/a^4+qCanR g γ (a^2)^3*((qCanRobin μ g γ (a^2)-qCritical μ)/a^2)/2) (𝓝[≠]0) (𝓝 (-(qCanonicalQuartic g γ)/4)) by convert H using 1 <;> first | rfl | ring_nf).congr'
  filter_upwards[self_mem_nhdsWithin] with a N;have X:a≠0:=N
  unfold qMixedFree;field_simp[X,Y.ne'] <;> ring
theorem strictly_lower_matched_free {g γ:ℝ}(G:0≤g)(Y:0<γ)(μ:ℝ):∀ᶠ a:ℝ in 𝓝[≠]0,qMixedFree μ (qCanRobin μ g γ (a^2)) g γ a<0:=by
  have B:= (robin_matched_canonical_free_energy μ g Y).eventually (Iio_mem_nhds (show -(qCanonicalQuartic g γ)/4<0 by linarith[qCanonicalQuartic_pos G Y]))
  filter_upwards[B,self_mem_nhdsWithin] with a A N
  have P:0<a^4:=lt_of_le_of_ne (by positivity) (Ne.symm (pow_ne_zero 4 (show a≠0 from N)))
  exact (by simpa using (div_lt_iff₀ P).mp (show _/a^4<0 from A))
#print axioms critical_canonical_free_energy
#print axioms robin_matched_canonical_free_energy
#print axioms strictly_lower_matched_free
end
end AdS4CFT3.Scalar.Thermal
