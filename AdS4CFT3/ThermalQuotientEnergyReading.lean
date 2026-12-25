import AdS4CFT3.ThermalQuotientLogScheme
import AdS4CFT3.ThermalQuotientMassExpansion
import AdS4CFT3.ThermalQuotientCanonicalClosure

/-! Thermodynamic normalization interface, per unit transverse area and
relative to the bald R=1 solution: E=Mren/γ, S=πR²/γ, 4πT=2, and mixed
UV boundary energy κ α_phys²/2. The regulated mass and its finite shift
are actually computed; these conventional physical inputs are explicit. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set MeasureTheory
open scoped Topology Interval
noncomputable section

def qVacOffset (R:ℝ):ℝ:=qVacMass R-R^2/2+1/2
lemma qVacOffset_sq (R:ℝ):qVacOffset R=(R-1)^2*(R+1)/2:=by unfold qVacOffset qVacMass;ring
def qEnergyReading (μ κ g γ a u:ℝ):ℝ:=
  let R:=qCanR g γ (a^2);let v:=qCanonicalField g γ a
  (qVacOffset R+R^3*(qAreaMass g γ (qShapeShift R) v u+γ*qLogCounter (Real.log (R/μ)) v u))/γ+
    R^3*κ*a^2/2
def qMixedFree (μ κ g γ a:ℝ):ℝ:=
  let R:=qCanR g γ (a^2)
  qVacOffset R/γ+R^3*(qRenMass g γ (qShapeShift R) (qCanRatio g γ a) (qCanScaledD g γ a)/γ+
    (κ-qCritical μ+Real.log R)*a^2/2)
lemma qCanRatio_source (g γ a:ℝ):qCanRatio g γ a 0=a:=by simp[qCanRatio,qGreen,qWG]
theorem regulated_mixed_free_limit {μ γ:ℝ}(M:0<μ)(Y:0<γ)(κ g a:ℝ)(A:0<qCanR g γ (a^2)):
    Tendsto (qEnergyReading μ κ g γ a) (𝓝[>]0) (𝓝 (qMixedFree μ κ g γ a)):=by
  let R:=qCanR g γ (a^2);let t:=qShapeShift R;let h:=qCanRatio g γ a;let p:=qCanScaledD g γ a
  have H:=minimal_scheme_mass_limit (qCanRatio_regular g γ a) g γ t (Real.log (R/μ))
  rw[qCanRatio_source] at H
  have J:=(((H.const_mul (R^3)).const_add (qVacOffset R)).div_const γ).add_const (R^3*κ*a^2/2)
  convert J using 1
  · ext u;unfold qEnergyReading;rw[qCanonical_as_ratio]
  · congr 1;change qVacOffset R/γ+R^3*(qRenMass g γ t h p/γ+(κ-qCritical μ+Real.log R)*a^2/2)=_
    rw[Real.log_div A.ne' M.ne'];unfold qCritical;field_simp[Y.ne'] <;> ring
lemma qSquare_punctured:Tendsto (fun a:ℝ=>a^2) (𝓝[≠]0) (𝓝[≠]0):=by
  apply tendsto_nhdsWithin_iff.mpr;constructor
  · simpa[Pi.pow_def] using ((continuous_id.pow 2).continuousAt (x:=(0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  · filter_upwards[self_mem_nhdsWithin] with a A;exact pow_ne_zero 2 (show a≠0 from A)
lemma qSquare_value:Tendsto (fun a:ℝ=>a^2) (𝓝[≠]0) (𝓝 0):=qSquare_punctured.mono_right nhdsWithin_le_nhds
lemma qSqTangent {f:ℝ→ℝ}{b:ℝ}(H:HasDerivAt f b 0):
    Tendsto (fun a:ℝ=>(f (a^2)-f 0)/a^2) (𝓝[≠]0) (𝓝 b):=by
  simpa[Function.comp_def,div_eq_mul_inv,mul_comm,smul_eq_mul] using H.tendsto_slope_zero.comp qSquare_punctured
lemma qR_value (g γ:ℝ):Tendsto (fun a:ℝ=>qCanR g γ (a^2)) (𝓝[≠]0) (𝓝 1):=by simpa[Function.comp_def,qCanR_zero] using (canonical_radius_jet g γ).continuousAt.tendsto.comp qSquare_value
lemma qLogR_ratio (g γ:ℝ):Tendsto (fun a:ℝ=>Real.log (qCanR g γ (a^2))/a^2) (𝓝[≠]0) (𝓝 (-(qTemperatureCoeff γ)/4)):=by
  have H:=(Real.hasDerivAt_log (show (1:ℝ)≠0 by norm_num)).comp_of_eq 0 (canonical_radius_jet g γ) (qCanR_zero g γ).symm
  simpa[qCanR_zero,Function.comp_def] using qSqTangent H
lemma qCanonical_mass_quartic (g γ:ℝ):
    Tendsto (fun a:ℝ=>qRenMass g γ (qShapeShift (qCanR g γ (a^2))) (qCanRatio g γ a) (qCanScaledD g γ a)/a^4)
      (𝓝[≠]0) (𝓝 (γ*((-(qTemperatureCoeff γ)/2)*qShapeOverlap+g/4*qQuarticOverlap+γ/4*qGravityOverlap))):=by
  have C:=(qCan_t_ratio g γ).comp qSquare_punctured
  have H:=(((qEnergyN_cont g γ).continuousAt (x:=(0,-qTemperatureCoeff γ/2))).tendsto.comp (qSquare_value.prodMk_nhds C)).const_mul γ
  apply (show Tendsto (fun a:ℝ=>γ*qEnergyN g γ (a^2,qShapeShift (qCanR g γ (a^2))/a^2)) (𝓝[≠]0) (𝓝 (γ*((-(qTemperatureCoeff γ)/2)*qShapeOverlap+g/4*qQuarticOverlap+γ/4*qGravityOverlap))) by simpa[qEnergyN_zero,Function.comp_def] using H).congr'
  filter_upwards[self_mem_nhdsWithin] with a A;have N:a≠0:=A
  have E:=canonical_mass_fourth_factor g γ a (qShapeShift (qCanR g γ (a^2))/a^2);rw[show a^2*(qShapeShift (qCanR g γ (a^2))/a^2)=qShapeShift (qCanR g γ (a^2)) by field_simp[N] ] at E
  rw[E];field_simp[N]
#print axioms regulated_mixed_free_limit
#print axioms qCanonical_mass_quartic
end
end AdS4CFT3.Scalar.Thermal
