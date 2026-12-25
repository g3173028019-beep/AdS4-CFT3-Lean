import AdS4CFT3.ThermalQuotientFixedBoundary
import AdS4CFT3.ThermalQuotientFreeKG
import AdS4CFT3.ThermalQuotientHairPhase
/-! The actual conical temperature and the UV trace on the fixed-κ hairy
family. τ=4πT falls strictly to the ordered side with increasing s=a²,
even at zero quartic self-interaction when gravity supplies the quartic. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section
def qFixedW (g γ s:ℝ):QSD:=(s,qFixedY g γ s)
def qFixedL (g γ s:ℝ):ℝ:=qLSection γ (qFixedW g γ s)
def qFixedV (g γ s:ℝ):ℝ:=qVSection g γ (qFixedW g γ s)
def qFixedTau (g γ s:ℝ):ℝ:=Real.exp (-(s*qFixedL g γ s))*((3-2*s*qFixedV g γ s)*qFixedR g γ s-1/qFixedR g γ s)
def qThermalSteep (g γ:ℝ):ℝ:=4*qCanonicalQuartic g γ/qShapeFactor
def qFixedField (g γ a:ℝ):ℝ→ℝ:=qHairField a (qFixedY g γ (a^2)).1
lemma qFixedW_strict (g γ:ℝ):∃d:ℝ→L[ℝ]QSD,HasStrictFDerivAt (qFixedW g γ) d 0:=by
  obtain ⟨d,D⟩:=qFixedY_strict g γ;exact ⟨_,(hasStrictFDerivAt_id (𝕜:=ℝ) 0).prodMk D⟩
lemma qFixedLV_strict (g γ:ℝ):(∃d:ℝ,HasStrictDerivAt (qFixedL g γ) d 0) ∧ (∃d:ℝ,HasStrictDerivAt (qFixedV g γ) d 0):=by
  obtain ⟨d,D⟩:=qFixedW_strict g γ;have K:=qSection_smooth g γ (qFixedY g γ 0)
  exact ⟨⟨_,((K.1.hasStrictFDerivAt_fderiv one_ne_zero).comp 0 D).hasStrictDerivAt⟩,⟨_,((K.2.1.hasStrictFDerivAt_fderiv one_ne_zero).comp 0 D).hasStrictDerivAt⟩⟩
lemma qFixedR_zero (g γ:ℝ):qFixedR g γ 0=1:=by simp[qFixedR]
lemma qFixedTau_zero (g γ:ℝ):qFixedTau g γ 0=2:=by norm_num[qFixedTau,qFixedR_zero]
lemma qFixedR_strict (g γ:ℝ):HasStrictDerivAt (qFixedR g γ) (qFixBase g γ/2) 0:=by
  obtain ⟨d,D⟩:=qFixedP_strict g γ
  apply ((hasStrictDerivAt_id (𝕜:=ℝ) (0:ℝ)).fun_mul D).exp.congr_deriv
  simp[qFixedP_zero]
lemma qThermal_steep_identity (g γ:ℝ):qTemperatureCoeff γ+2*qFixBase g γ= -qThermalSteep g γ:=by
  rw[shape_temperature_reciprocity,qFixBase,qThermalSteep];field_simp[qShapeFactor_positive.ne'];unfold qShapeFactor qCanonicalQuartic qBareFourth;ring
lemma qThermalSteep_positive {g γ:ℝ}(G:0≤g)(Y:0<γ):0<qThermalSteep g γ:=div_pos (mul_pos (by norm_num) (qCanonicalQuartic_pos G Y)) qShapeFactor_positive
theorem fixed_thermal_tangent (g γ:ℝ):HasStrictDerivAt (qFixedTau g γ) (-(qThermalSteep g γ)) 0:=by
  obtain ⟨⟨l,L⟩,⟨v,V⟩⟩:=qFixedLV_strict g γ
  have I:=hasStrictDerivAt_id (𝕜:=ℝ) (0:ℝ);have R:=qFixedR_strict g γ
  have E:=((I.fun_mul L).neg).exp
  have A:=((hasStrictDerivAt_const (0:ℝ) (3:ℝ)).sub ((I.const_mul 2).fun_mul V)).fun_mul R
  have B:=(hasStrictDerivAt_const (0:ℝ) (1:ℝ)).div R (by rw[qFixedR_zero];norm_num)
  apply (E.fun_mul (A.sub B)).congr_deriv
  simp only[id_eq,Pi.neg_apply,Pi.sub_apply,Pi.div_apply,mul_zero,zero_mul,zero_add,add_zero,sub_zero,qFixedR_zero,Real.exp_zero,neg_zero,one_div_one,div_one,one_mul,mul_one]
  have H:=qCSection_zero g γ (qFixedY g γ 0);rw[qCSection,qShapeC_zero] at H
  change qFixedL g γ 0+qFixedV g γ 0= -(qTemperatureCoeff γ)/2 at H
  rw[←qThermal_steep_identity];linear_combination -2*H
theorem fixed_thermal_cone (g γ a:ℝ):Tendsto (qConeReading g γ (qFixedR g γ (a^2)) (qFixedField g γ a)) (𝓝[<](1:ℝ)) (𝓝 (qFixedTau g γ (a^2))):=by
  let y:=qFixedY g γ (a^2);let R:=qFixedR g γ (a^2);have P:0<R:=Real.exp_pos _
  have K:=actual_areal_temperature g γ P (qFromRatio_seed (qHairH_reg a y.1))
  have E:qAreaTemperature g γ R (qFixedField g γ a)=qFixedTau g γ (a^2):=by
    unfold qAreaTemperature qFixedField;rw[qHair_hlapse γ a y,qFixedTau,show 2*γ*qPotential g (qHairField a y.1 1)=2*(γ*qPotential g (qHairField a y.1 1)) by ring,qHair_hpotential g γ a y,mul_assoc (2:ℝ) (a^2)];rfl
  rw[←E];exact K
theorem fixed_physical_robin {μ:ℝ}(M:0<μ)(g γ a:ℝ):
    Tendsto (fun u:ℝ=>qFixedField g γ a u/u^(3/4:ℝ)+a*Real.log (μ*sqrt u/qFixedR g γ (a^2))) (𝓝[>]0) (𝓝 (a*qCritical μ)):=by
  let y:=qFixedY g γ (a^2);let z:=y.1;let R:=qFixedR g γ (a^2)
  have H:=(qHairField_trace a z).add_const (a*(Real.log μ-Real.log R))
  have E:a*qCritical μ=a*(3*Real.log 2)+a^3*qEvaluate (qPSolve z) 0+a*(Real.log μ-Real.log R):=by
    rw[show qEvaluate (qPSolve z) 0=qFixedP g γ (a^2) from qEvaluate_apply _ qUZero,show Real.log R=a^2*qFixedP g γ (a^2) from Real.log_exp _];unfold qCritical;ring
  rw[E];apply H.congr';filter_upwards[self_mem_nhdsWithin] with u U
  rw[Real.log_div (mul_pos M (Real.sqrt_pos.mpr (show 0<u from U))).ne' (show qFixedR g γ (a^2)≠0 from (Real.exp_pos _).ne'),Real.log_mul M.ne' (Real.sqrt_pos.mpr (show 0<u from U)).ne',Real.log_sqrt (show 0≤u from le_of_lt U)]
  unfold qLarge;change _=qHairField a z u/u^(3/4:ℝ)+a*(Real.log μ+Real.log u/2-Real.log R);ring
#print axioms fixed_thermal_tangent
#print axioms fixed_physical_robin
end
end AdS4CFT3.Scalar.Thermal
