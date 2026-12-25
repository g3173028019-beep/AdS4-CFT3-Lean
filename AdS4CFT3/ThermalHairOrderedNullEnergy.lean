import AdS4CFT3.ThermalHairNullEnergyEstimate
import AdS4CFT3.ThermalHairCharacteristicUniform

/-!
# A nonmodal characteristic stability estimate on the actual ordered branch

The coefficients in the wave equation are the true lapse, blackening and
constrained Einstein–scalar potential on the small finite-hair branch.
No continuum set of radial modes is posited. The exact spectral gap
computed from the nonlinear boundary equation also bounds the evolving
BF logarithmic amplitude in terms of the work and absorbed horizon flux.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

abbrev QOrderedNullEvolution (μ g γ a t0 t1 : ℝ) (H V : ℝ→ℝ→ℝ) (α β dα dβ d p : ℝ→ℝ) :=
  QCharEvolution (qTR g γ a) μ (qCritical μ) t0 t1 (qThermalHessianD g γ a) (qThermalHessianF g γ a)
    (qThermalHessianU g γ a) H V α β dα dβ d p

abbrev qOrderedSliceEnergy (μ g γ a : ℝ) :=
  qCharSliceEnergy μ (qCritical μ) (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a)

structure QOrderedNullEstimate (μ g γ a : ℝ) : Prop where
  driven : ∀ {t0 t1 E0 : ℝ} {H V : ℝ→ℝ→ℝ} {α β dα dβ d p : ℝ→ℝ},
    QOrderedNullEvolution μ g γ a t0 t1 H V α β dα dβ d p → t0≤t1 →
    Tendsto (qOrderedSliceEnergy μ g γ a H α t0) (qBFPhysicalExhaustion (qTR g γ a)) (𝓝 E0) →
    QBFQuadraticTrial (qTR g γ a) μ (H t1) (α t1) (β t1) →
    a^2*qLevelGapCoeff g γ (qFixBase g γ) (qFixedX g γ (a^2))*(α t1)^2/2+
      qCharHeatLoss (qTR g γ a) t0 t1 d ≤ E0+qCharExternalWork (qCritical μ) t0 t1 α β dα
  closed : ∀ {t0 t1 E0 : ℝ} {H V : ℝ→ℝ→ℝ} {α β dα dβ d p : ℝ→ℝ},
    QOrderedNullEvolution μ g γ a t0 t1 H V α β dα dβ d p → t0≤t1 →
    Tendsto (qOrderedSliceEnergy μ g γ a H α t0) (qBFPhysicalExhaustion (qTR g γ a)) (𝓝 E0) →
    QBFQuadraticTrial (qTR g γ a) μ (H t1) (α t1) (β t1) → (∀ t∈Icc t0 t1,β t=qCritical μ*α t) →
    ∃ E1 : ℝ,Tendsto (qOrderedSliceEnergy μ g γ a H α t1) (qBFPhysicalExhaustion (qTR g γ a)) (𝓝 E1) ∧
      0≤E1 ∧ E1≤E0 ∧ E1+qCharHeatLoss (qTR g γ a) t0 t1 d=E0 ∧
        a^2*qLevelGapCoeff g γ (qFixBase g γ) (qFixedX g γ (a^2))*(α t1)^2/2≤E1
  unique : ∀ {t0 t1 : ℝ} {H V : ℝ→ℝ→ℝ} {α β dα dβ d p : ℝ→ℝ},
    QOrderedNullEvolution μ g γ a t0 t1 H V α β dα dβ d p → t0≤t1 →
    Tendsto (qOrderedSliceEnergy μ g γ a H α t0) (qBFPhysicalExhaustion (qTR g γ a)) (𝓝 0) →
    QBFQuadraticTrial (qTR g γ a) μ (H t1) (α t1) (β t1) → (∀ t∈Icc t0 t1,β t=qCritical μ*α t) →
    (∀ r,qTR g γ a<r → H t1 r=0) ∧ qCharHeatLoss (qTR g γ a) t0 t1 d=0

theorem actual_ordered_characteristic_energy {μ g γ : ℝ} (M : 0<μ) (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,QOrderedNullEstimate μ g γ a := by
  filter_upwards [actual_thermal_jacobi_reference M Y.ne' g,
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_optical_end g γ),
    fixed_boundary_transverse_gap M g γ,fixed_boundary_above_transverse M G Y] with a A N gap positive
  constructor
  · intro t0 t1 E0 H V α β dα dβ d p wave T E F
    rw [←gap]; exact qChar_driven_budget A N wave T E F
  · intro t0 t1 E0 H V α β dα dβ d p wave T E F C
    rw [←gap]; exact qChar_sourceless_lyapunov A N wave T E F positive.le C
  · intro t0 t1 H V α β dα dβ d p wave T E F C
    exact qChar_zero_initial_unique A N wave T E F positive C rfl

/-- The physical evolution assumptions are checked from regular rescaled
BF and horizon data rather than a bound on an already renormalized flux. -/
theorem actual_ordered_characteristic_from_uniform {μ γ : ℝ} (M : 0<μ) (Y : γ≠0) (g : ℝ) :
    ∀ᶠ a : ℝ in 𝓝[≠]0,∀ {t0 t1 : ℝ} {H V : ℝ→ℝ→ℝ} {α β dα dβ d p : ℝ→ℝ},
      QCharacteristicWave (qTR g γ a) (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a) H V →
      QCharSlabRegular (qTR g γ a) (qThermalHessianD g γ a) (qThermalHessianF g γ a) (qThermalHessianU g γ a) H V →
      QCharTraceWindow (qTR g γ a) μ t0 t1 H V α β dα dβ d p →
      QCharUniformData (qTR g γ a) μ t0 t1 H V α dα → QOrderedNullEvolution μ g γ a t0 t1 H V α β dα dβ d p := by
  filter_upwards [actual_thermal_jacobi_reference M Y g,
    eventually_nhdsWithin_of_eventually_nhds (actual_ordered_optical_end g γ)] with a A N
  intro t0 t1 H V α β dα dβ d p wave J W U
  exact ⟨wave,J,W,qChar_bounds_of_data A N U⟩

#print axioms actual_ordered_characteristic_energy
#print axioms actual_ordered_characteristic_from_uniform
end
end AdS4CFT3.Scalar.Thermal
