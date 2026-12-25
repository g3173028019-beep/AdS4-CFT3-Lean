import AdS4CFT3.ThermalHairDrivenRobin
import AdS4CFT3.ThermalHairOrderedStability
import AdS4CFT3.ThermalHairMatchedTransition

/-!
# Fixed-area static susceptibility at the ordered thermal branch

Convention: the external mixed scalar source is j=κα−β.
The induced BF leading coefficient is α=χ_stat j. The zero conserved
mass-charge sector fixes the horizon area *during the perturbation*;
the area and temperature of the background are allowed to change
along the ordered branch. Thus χ_stat below is not an isothermal
susceptibility. The pole residue is expressed in both amplitude
and the physical temperature; no frequency continuation is made.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qOrderedSusceptibility (μ g γ a : ℝ) := (qCritical μ-qLevelRobin μ g γ a)⁻¹

/-- The mixing of BF counterterms shifts the physical boundary coupling
and the response-to-source ratio equally, even away from an expansion
point. The susceptibility has no subtraction-scale dependence. -/
lemma qOrderedSusceptibility_scale_invariant {μ ν : ℝ} (M : 0<μ) (N : 0<ν) (g γ a : ℝ) :
    qOrderedSusceptibility μ g γ a=qOrderedSusceptibility ν g γ a := by
  change (qCritical μ-qBFBeta (qTR g γ a) μ 1 (qLevelTangentProfile g γ a)/qBFAlpha (qTR g γ a) 1)⁻¹=_
  change _=(qCritical ν-qBFBeta (qTR g γ a) ν 1 (qLevelTangentProfile g γ a)/qBFAlpha (qTR g γ a) 1)⁻¹
  have R : 0<qTR g γ a := Real.exp_pos _
  rw [qBFRobin_unit R M,qBFRobin_unit R N]
  congr 1; ring

theorem actual_ordered_unit_drive {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0, ∀ j : ℝ,
      ∃ (v : ℝ → ℝ) (w : QBFTrace),
        QBFRegularStatic (qTR g γ a) μ (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a) v w ∧
        qBFRobinDrive (qCritical μ) w=j ∧ w.source=j*qOrderedSusceptibility μ g γ a ∧
        (∀ (v' : ℝ → ℝ) (w' : QBFTrace),
          QBFRegularStatic (qTR g γ a) μ (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a) v' w' →
          qBFRobinDrive (qCritical μ) w'=j → (∀ r, qTR g γ a<r → v' r=v r) ∧ w'=w) := by
  filter_upwards [actual_thermal_jacobi_reference M Y.ne' g,fixed_boundary_above_transverse M G Y,
    eventually_nhdsWithin_of_eventually_nhds (qThermalHessian_principal_positive g γ)] with a A K P
  intro j
  obtain ⟨v,h,uniq⟩ := bf_static_driven_unique A (fun r p => (P r p).ne') K.ne' j
  exact ⟨_,_,v,h,qBFDrivenTrace_source A.source j,uniq⟩

/-- The a⁻² divergence is obtained by inversion of a proven nonzero
leading coefficient, including its exact normalization. -/
theorem actual_ordered_response_pole {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    Tendsto (fun a => a^2*qOrderedSusceptibility μ g γ a) (𝓝[≠]0) (𝓝 ((2*qBareFourth g γ)⁻¹)) := by
  have B : 0<qBareFourth g γ := add_pos_of_nonneg_of_pos (mul_nonneg G qQuartic_positive.le) (mul_pos Y qGravityOverlap_pos)
  have T := (fixed_boundary_transverse_scaled_gap M g γ).inv₀ (mul_ne_zero (by norm_num) B.ne')
  apply T.congr'
  filter_upwards with a
  simp [qOrderedSusceptibility,div_eq_mul_inv,mul_comm]

/-- In the actual physical temperature T=τ/(4π) the critical exponent
is one and the residue is steep/(8π times the bare quartic overlap). -/
theorem actual_ordered_temperature_pole {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    Tendsto (fun a => (1/(2*Real.pi)-qMatchedTemperature g γ a)*qOrderedSusceptibility μ g γ a)
      (𝓝[≠]0) (𝓝 (qThermalSteep g γ/(8*Real.pi*qBareFourth g γ))) := by
  have J := (qMatchedBranch_temperature_ratio g γ).neg.mul (actual_ordered_response_pole M G Y)
  have V : -(-qThermalSteep g γ/(4*Real.pi))*(2*qBareFourth g γ)⁻¹=
      qThermalSteep g γ/(8*Real.pi*qBareFourth g γ) := by ring
  rw [V] at J; apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with a A
  have n : a≠0 := A
  field_simp [n]; ring

/-- Parameterize by the *prescribed* temperature deficit d=2−4πT
using the verified inverse branch. This is not just a limit along
an arbitrary unobserved sequence of amplitudes. -/
theorem actual_prescribed_response_pole {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    Tendsto (fun d => d*qOrderedSusceptibility μ g γ (qThermAmplitude G Y d))
      (𝓝[>]0) (𝓝 (qThermalSteep g γ/(2*qBareFourth g γ))) := by
  have T := (actual_ordered_temperature_pole M G Y).comp ((qThermAmplitude_limit G Y).mono_right (nhdsGT_le_nhdsNE 0))
  have J := T.const_mul (4*Real.pi)
  have E : 4*Real.pi*(qThermalSteep g γ/(8*Real.pi*qBareFourth g γ))=qThermalSteep g γ/(2*qBareFourth g γ) := by
    field_simp [Real.pi_ne_zero]; ring
  rw [E] at J; apply J.congr'
  filter_upwards [exact_prescribed_temperature G Y] with d V
  change 4*Real.pi*((1/(2*Real.pi)-qFixedTau g γ (qThermAmplitude G Y d^2)/(4*Real.pi))*
    qOrderedSusceptibility μ g γ (qThermAmplitude G Y d))=_
  rw [V]; field_simp [Real.pi_ne_zero]; ring

theorem actual_prescribed_response_diverges {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    Tendsto (fun d => qOrderedSusceptibility μ g γ (qThermAmplitude G Y d)) (𝓝[>]0) atTop := by
  have B : 0<qBareFourth g γ := add_pos_of_nonneg_of_pos (mul_nonneg G qQuartic_positive.le) (mul_pos Y qGravityOverlap_pos)
  have P : 0<qThermalSteep g γ/(2*qBareFourth g γ) := div_pos (qThermalSteep_positive G Y) (by positivity)
  have T := (actual_prescribed_response_pole M G Y).pos_mul_atTop P (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with d h
  have n := (show 0<d from h).ne'
  field_simp [n]

#print axioms actual_ordered_unit_drive
#print axioms actual_ordered_temperature_pole
#print axioms actual_prescribed_response_diverges
end
end AdS4CFT3.Scalar.Thermal
