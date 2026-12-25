import AdS4CFT3.ThermalHairDifferentialCapacity

/-!
# True Helmholtz curvature from the differentiated bulk first law

A quadratic little-o expansion does not determine a limit of second
derivatives. This file first differentiates the renormalized first law
at nonzero amplitudes, uses the positive ordered solution at prescribed
temperature, and only then takes the critical limit. The genuine
radial area heat capacity equals −T times the directly differentiated
free energy. The conclusion concerns this homogeneous pair of saddles.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qPhysicalFreeCooling (μ : ℝ) {g γ : ℝ} (G : 0≤g) (Y : 0<γ) (d : ℝ) : ℝ :=
  qFixedSaddleGap μ g γ (qThermAmplitude G Y d)

lemma qOrderedAmplitude_diff {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ d : ℝ in 𝓝[>]0, DifferentiableAt ℝ (qThermAmplitude G Y) d := by
  have C := ((qThermalCondS_C1 G Y).eventually (by decide)).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have P := (qThermCond_sign G Y).filter_mono (nhdsGT_le_nhdsNE 0)
  filter_upwards [C,P,self_mem_nhdsWithin] with d V S (h : 0<d)
  exact (((Real.hasDerivAt_sqrt ((S.1.mpr h).ne')).comp d (V.differentiableAt one_ne_zero).hasDerivAt)).differentiableAt

lemma qOrderedTemperature_germ {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ d : ℝ in 𝓝[>]0, (fun e => qMatchedTemperature g γ (qThermAmplitude G Y e)) =ᶠ[𝓝 d]
      (fun e => (2-e)/(4*Real.pi)) := by
  apply (eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Ioi).mpr
  filter_upwards [exact_prescribed_temperature G Y] with d D
  unfold qMatchedTemperature; rw [D]

/-- At every sufficiently small **nonzero** prescribed cooling,
the true free energy has derivative equal to the independently
calculated area-entropy gap with the physical temperature Jacobian. -/
theorem actual_free_cooling_jet {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ d : ℝ in 𝓝[>]0, HasDerivAt (qPhysicalFreeCooling μ G Y)
      (qPhysicalEntropyCooling G Y d/(4*Real.pi)) d := by
  have A := (qThermAmplitude_limit G Y).mono_right nhdsWithin_le_nhds
  filter_upwards [A.eventually (actual_matched_helmholtz_derivative M Y.ne' g),
    A.eventually (qMatchedTau_amplitude g γ),qOrderedTemperature_germ G Y,qOrderedAmplitude_diff G Y]
    with d F T W D
  let a := qThermAmplitude G Y d
  have TD : DifferentiableAt ℝ (qMatchedTemperature g γ) a := T.1.div_const (4*Real.pi)
  have J := (TD.hasDerivAt.comp d D.hasDerivAt).congr_of_eventuallyEq W.symm
  have K := (((hasDerivAt_id' d).const_sub (2:ℝ)).div_const (4*Real.pi)).unique J
  change -1/(4*Real.pi)=deriv (qMatchedTemperature g γ) a*deriv (qThermAmplitude G Y) d at K
  apply (F.comp d D.hasDerivAt).congr_deriv
  change (-qFixedSaddleEntropyGap g γ a*deriv (qMatchedTemperature g γ) a)*deriv (qThermAmplitude G Y) d=
    qFixedSaddleEntropyGap g γ a/(4*Real.pi)
  rw [mul_assoc,←K]; ring

lemma qOrderedEntropy_diff {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ d : ℝ in 𝓝[>]0, DifferentiableAt ℝ (qPhysicalEntropyCooling G Y) d := by
  have C := ((qEntropyCoolingExt_C1 G Y).eventually (by decide)).filter_mono
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  filter_upwards [C,qEntropyCooling_actual_germ G Y] with d J E
  exact (J.differentiableAt one_ne_zero).congr_of_eventuallyEq E

/-- A genuine second derivative exists on the ordered side and
equals the area-entropy response. This is not an assertion about
the curvature of an arbitrary twice-differentiated Taylor error. -/
theorem actual_free_cooling_second_jet {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ d : ℝ in 𝓝[>]0, HasDerivAt (deriv (qPhysicalFreeCooling μ G Y))
      (deriv (qPhysicalEntropyCooling G Y) d/(4*Real.pi)) d := by
  have E : ∀ᶠ d : ℝ in 𝓝[>]0, (deriv (qPhysicalFreeCooling μ G Y)) =ᶠ[𝓝 d]
      (fun z => qPhysicalEntropyCooling G Y z/(4*Real.pi)) :=
    (eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Ioi).mpr
      ((actual_free_cooling_jet M G Y).mono fun _ h => h.deriv)
  filter_upwards [E,qOrderedEntropy_diff G Y] with d e j
  exact (j.hasDerivAt.div_const _).congr_of_eventuallyEq e

/-- Direct ordered-side curvature result for the physical free
energy as a function of normalized cooling. With actual temperature
T the measured curvature acquires the factor (4π)². -/
theorem actual_free_cooling_curvature_limit {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    Tendsto (deriv (deriv (qPhysicalFreeCooling μ G Y))) (𝓝[>]0)
      (𝓝 (-(qShapeFactor)/(8*qThermalSteep g γ))) := by
  have D := (actual_ordered_entropy_derivative_limit G Y).div_const (4*Real.pi)
  have K : -(Real.pi*qShapeFactor)/(2*qThermalSteep g γ)/(4*Real.pi)=
      -qShapeFactor/(8*qThermalSteep g γ) := by field_simp [Real.pi_ne_zero] <;> ring
  rw [K] at D
  exact D.congr' ((actual_free_cooling_second_jet M G Y).mono fun _ h => h.deriv.symm)

/-- The finite-cooling identity between two genuinely local readings
of the capacity: T∂T ΔS and −T∂²T ΔF. -/
theorem actual_area_free_capacity_agree {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ d : ℝ in 𝓝[>]0, qPhysicalCapacityGap G Y d =
      -(2-d)*(4*Real.pi)*deriv (deriv (qPhysicalFreeCooling μ G Y)) d := by
  filter_upwards [actual_free_cooling_second_jet M G Y] with d J
  rw [J.deriv,qPhysicalCapacityGap]; field_simp [Real.pi_ne_zero]

#print axioms actual_free_cooling_jet
#print axioms actual_free_cooling_curvature_limit
#print axioms actual_area_free_capacity_agree
end
end AdS4CFT3.Scalar.Thermal
