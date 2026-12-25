import AdS4CFT3.ThermalHairIsothermalSusceptibility
import AdS4CFT3.ThermalHairBaldIsothermal

/-!
# The same-temperature susceptibility amplitude ratio is exactly two

χ_hot is fixed-temperature to linear order on Schwarzschild; χ_cold
is the derivative of the locally inverted *nonlinear* isothermal
Einstein–KG branch. Thus the high/low ratio of two is a consequence of
the geometry and the physical BF readouts. Holding horizon area in the
perturbation instead yields a demonstrably different ratio.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

theorem actual_isothermal_temperature_residue {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    Tendsto (fun a => (1/(2*Real.pi)-qMatchedTemperature g γ a)*qIsothermalSusceptibility g γ a)
      (𝓝[≠]0) (𝓝 (1/(2*Real.pi*qShapeFactor))) := by
  have J:=(qMatchedBranch_temperature_ratio g γ).neg.mul (actual_ordered_isothermal_pole G Y)
  have V : -(-qThermalSteep g γ/(4*Real.pi))*(2*qCanonicalQuartic g γ)⁻¹=1/(2*Real.pi*qShapeFactor) := by
    unfold qThermalSteep; field_simp [qShapeFactor_positive.ne',(qCanonicalQuartic_pos G Y).ne',Real.pi_ne_zero] <;> ring
  rw [V] at J; apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with a n
  have N : a≠0 := n
  field_simp [N]; ring

theorem actual_isothermal_prescribed_residue {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    Tendsto (fun d=>d*qIsothermalSusceptibility g γ (qThermAmplitude G Y d)) (𝓝[>]0) (𝓝 (2/qShapeFactor)) := by
  have T:=(actual_isothermal_temperature_residue G Y).comp ((qThermAmplitude_limit G Y).mono_right (nhdsGT_le_nhdsNE 0))
  have J:=T.const_mul (4*Real.pi)
  have E : 4*Real.pi*(1/(2*Real.pi*qShapeFactor))=2/qShapeFactor := by field_simp [Real.pi_ne_zero] <;> ring
  rw [E] at J; apply J.congr'
  filter_upwards [exact_prescribed_temperature G Y] with d V
  change 4*Real.pi*((1/(2*Real.pi)-qFixedTau g γ (qThermAmplitude G Y d^2)/(4*Real.pi))*
    qIsothermalSusceptibility g γ (qThermAmplitude G Y d))=_
  rw [V]; field_simp [Real.pi_ne_zero] <;> ring

theorem actual_isothermal_cold_diverges {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    Tendsto (fun d=>qIsothermalSusceptibility g γ (qThermAmplitude G Y d)) (𝓝[>]0) atTop := by
  have Q:=(actual_isothermal_prescribed_residue G Y).pos_mul_atTop (div_pos (by norm_num) qShapeFactor_positive)
    (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  apply Q.congr'; filter_upwards [self_mem_nhdsWithin] with d p
  field_simp [(show 0<d from p).ne']

/-- Actual horizon-normalized canonical response. The cancellation
of the interacting quartic is a consequence, not an input. -/
theorem actual_isothermal_susceptibility_ratio {g γ : ℝ} (μ : ℝ) (G : 0≤g) (Y : 0<γ) :
    Tendsto (fun d=>qBaldSusceptibility μ d/qIsothermalSusceptibility g γ (qThermAmplitude G Y d))
      (𝓝[>]0) (𝓝 2) := by
  have T:=(actual_hot_bald_residue μ).div (actual_isothermal_prescribed_residue G Y)
    (div_pos (by norm_num) qShapeFactor_positive).ne'
  have E : (4/qShapeFactor)/(2/qShapeFactor)=2 := by field_simp [qShapeFactor_positive.ne']; norm_num
  rw [E] at T; apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with d p
  exact mul_div_mul_left _ _ (show 0<d from p).ne'

/-- At the same ordered saddle, relaxing its area while holding
temperature fixed multiplies the leading static response by B_bare/B_can.
It is strictly larger than unity under gravitational backreaction. -/
theorem actual_ensemble_susceptibility_ratio {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    Tendsto (fun a=>qIsothermalSusceptibility g γ a/qOrderedSusceptibility μ g γ a) (𝓝[≠]0)
      (𝓝 (qBareFourth g γ/qCanonicalQuartic g γ)) ∧ 1<qBareFourth g γ/qCanonicalQuartic g γ := by
  have B : 0<qBareFourth g γ:=add_pos_of_nonneg_of_pos (mul_nonneg G qQuartic_positive.le) (mul_pos Y qGravityOverlap_pos)
  have C:=qCanonicalQuartic_pos G Y
  have T:=(actual_ordered_isothermal_pole G Y).div (actual_ordered_response_pole M G Y)
    (inv_ne_zero (mul_ne_zero (by norm_num) B.ne'))
  have E : (2*qCanonicalQuartic g γ)⁻¹/(2*qBareFourth g γ)⁻¹=qBareFourth g γ/qCanonicalQuartic g γ := by
    field_simp [B.ne',C.ne']
  rw [E] at T
  refine ⟨T.congr' ?_,(one_lt_div C).mpr ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with a n
    exact mul_div_mul_left _ _ (pow_ne_zero 2 (show a≠0 from n))
  · have J:=qBare_canonical_difference g γ
    linarith [show 0<γ*qShapeFactor^2/4 by positivity [qShapeFactor_positive]]

#print axioms actual_isothermal_susceptibility_ratio
#print axioms actual_ensemble_susceptibility_ratio
end
end AdS4CFT3.Scalar.Thermal
