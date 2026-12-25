import AdS4CFT3.ThermalHairBaldThermalTransition

/-!
# Two-sided static amplitude ratio at fixed horizon area

Compare equally detuned *background* temperatures 4πT=2±d.
Every perturbation is the static scalar response at zero reduced mass
charge. On the ordered side this fixes horizon area, not temperature;
there is therefore no reason for the isothermal mean-field amplitude
ratio two to be exact. Gravity supplies an explicit correction, with
a sign controlled by previously established analytic overlap bounds.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qBaldSusceptibility (μ d : ℝ) := (qBaldThermalGap μ d)⁻¹

/-- The high-temperature branch has a unique actual horizon-regular
solution for every mixed drive j. Its source is j times χ_bald. -/
theorem actual_hot_bald_drive {μ : ℝ} (M : 0<μ) :
    ∀ᶠ d : ℝ in 𝓝[>]0, ∀ j : ℝ, let R := qVacR (2+d)
      ∃ (v : ℝ→ℝ) (z : QBFTrace), QBFRegularStatic R μ (fun _=>1) (qSchwF R) qSchwPotential v z ∧
        qBFRobinDrive (qCritical μ) z=j ∧ z.source=j*qBaldSusceptibility μ d ∧
        (∀ (v' : ℝ→ℝ) (w : QBFTrace), QBFRegularStatic R μ (fun _=>1) (qSchwF R) qSchwPotential v' w →
          qBFRobinDrive (qCritical μ) w=j → (∀ r, R<r → v' r=v r) ∧ w=z) := by
  have V : Tendsto (fun d : ℝ => 2+d) (𝓝[>]0) (𝓝 2) := by simpa using qTemperature_detune (σ:=1)
  filter_upwards [V.eventually (actual_vacuum_thermal_reference M),V.eventually actual_vacuum_principal_pos,
    qBald_above_threshold (μ:=μ)] with d B P K
  intro j
  let R := qVacR (2+d)
  have E : (qSchwTrace R μ).response/(qSchwTrace R μ).source=qCriticalThermal μ (2+d) :=
    qSchwTrace_ratio (qVacR_positive _) μ
  have N : qCritical μ≠(qSchwTrace R μ).response/(qSchwTrace R μ).source := E ▸ K.ne'
  obtain ⟨w,h,V⟩ := bf_static_driven_unique B (fun r p => (P r p).ne') N j
  refine ⟨_,_,w,h,?_,V⟩
  rw [qBFDrivenTrace_source B.source,E]; rfl

/-- From either sign of detuning the inverse response has a simple
zero; the positive-temperature-side physical susceptibility diverges
as 4/(shapeFactor d). -/
theorem actual_hot_bald_residue (μ : ℝ) :
    Tendsto (fun d => d*qBaldSusceptibility μ d) (𝓝[>]0) (𝓝 (4/qShapeFactor)) := by
  have J := ((qBaldThermalGap_limit μ).mono_left (nhdsGT_le_nhdsNE 0)).inv₀ (div_pos qShapeFactor_positive (by norm_num)).ne'
  rw [inv_div] at J; apply J.congr'
  filter_upwards with d; simp [qBaldSusceptibility,div_eq_mul_inv,mul_comm]

theorem actual_hot_bald_diverges (μ : ℝ) :
    Tendsto (qBaldSusceptibility μ) (𝓝[>]0) atTop := by
  have Q := (actual_hot_bald_residue μ).pos_mul_atTop (div_pos (by norm_num) qShapeFactor_positive)
    (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  apply Q.congr'
  filter_upwards [self_mem_nhdsWithin] with d p
  field_simp [(show 0<d from p).ne']

def qStaticAmplitudeRatio (g γ : ℝ) := 2*qBareFourth g γ/qCanonicalQuartic g γ

/-- At equal |T−Tc| the high- and low-side physical response ratio
approaches 2 B_bare/B_canonical. It is unrelated to an angular mode
or a fluctuation-dissipation assumption. -/
theorem actual_static_amplitude_ratio {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    Tendsto (fun d => qBaldSusceptibility μ d/qOrderedSusceptibility μ g γ (qThermAmplitude G Y d))
      (𝓝[>]0) (𝓝 (qStaticAmplitudeRatio g γ)) := by
  have B : 0<qBareFourth g γ := add_pos_of_nonneg_of_pos (mul_nonneg G qQuartic_positive.le) (mul_pos Y qGravityOverlap_pos)
  have E := (actual_hot_bald_residue μ).div (actual_prescribed_response_pole M G Y)
    (div_pos (qThermalSteep_positive G Y) (by positivity)).ne'
  have Q : (4/qShapeFactor)/(qThermalSteep g γ/(2*qBareFourth g γ))=qStaticAmplitudeRatio g γ := by
    unfold qStaticAmplitudeRatio qThermalSteep
    field_simp [qShapeFactor_positive.ne',(qCanonicalQuartic_pos G Y).ne',B.ne'] <;> ring
  rw [Q] at E
  apply E.congr'
  filter_upwards [self_mem_nhdsWithin] with d p
  exact mul_div_mul_left _ _ (show 0<d from p).ne'

lemma qBare_canonical_difference (g γ : ℝ) :
    qBareFourth g γ-qCanonicalQuartic g γ=γ*qShapeFactor^2/4 := by
  unfold qBareFourth qCanonicalQuartic qShapeFactor; ring

/-- The departure from two is strictly positive, including pure
backreaction g=0. The RHS identifies the precise ensemble correction. -/
theorem qStaticAmplitudeRatio_excess {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    qStaticAmplitudeRatio g γ-2=γ*qShapeFactor^2/(2*qCanonicalQuartic g γ) ∧
      2<qStaticAmplitudeRatio g γ := by
  have K := qCanonicalQuartic_pos G Y
  have H : qStaticAmplitudeRatio g γ-2=γ*qShapeFactor^2/(2*qCanonicalQuartic g γ) := by
    unfold qStaticAmplitudeRatio
    field_simp [K.ne']
    linear_combination 4*(qBare_canonical_difference g γ)
  exact ⟨H,sub_pos.mp (H ▸ div_pos (mul_pos Y (sq_pos_of_pos qShapeFactor_positive)) (by positivity))⟩

#print axioms actual_hot_bald_drive
#print axioms actual_static_amplitude_ratio
#print axioms qStaticAmplitudeRatio_excess
end
end AdS4CFT3.Scalar.Thermal
