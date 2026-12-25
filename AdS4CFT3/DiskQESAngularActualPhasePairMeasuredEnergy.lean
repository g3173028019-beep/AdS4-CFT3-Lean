import AdS4CFT3.DiskQESAngularInfiniteCubicPhysicalModeFamily
import AdS4CFT3.DiskQESAngularWeakPhasePairProjection

/-!
# Actual measured positive-mode pair energy and projection
The physical normalized pair energy is exactly four times
the corresponding single signed-integer quadratic Parseval
contribution. Two signed integer channels and the factor
1/2 between the Hilbert squared norm and Jacobi density
account for the factor four. This normalization is derived
with the literal actual physical radial modal energy.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem physical_classical_mode_density_integral {q : ℕ} {F v : ℝ→ℝ}
    (G : MixedPhysicalModeResponse q F v):
    IntegrableOn (physicalClassicalModeDensity q v) (Ioo (0:ℝ) 1) volume ∧
      (∫t in Ioo (0:ℝ) 1,physicalClassicalModeDensity q v t)=actualModeEnergy q v := by
  have I:=physical_mode_radial_energy_integrable G
  have E:physicalClassicalModeDensity q v=modeWeakPair q v v:=by
    funext t
    unfold physicalClassicalModeDensity modeWeakPair
    ring
  rw [E]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp I,?_⟩
  unfold actualModeEnergy
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]

theorem actual_measured_phase_pair_norm {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) {u : DiskEnergyHilbert}
    (U : u∈periodicPhysicalClosure H P) {q : ℕ} (Q : 0<q) {F J v w : ℝ→ℝ}
    (G : PhysicalMeasuredClosedMode q F (physicalClosureHeight H (periodic_gradient_closure_le H P U)) u 0 v)
    (K : PhysicalMeasuredClosedMode q J (physicalClosureHeight H (periodic_gradient_closure_le H P U)) u (0-π/2) w):
    ‖physicalPhasePairVector G.physical K.physical‖^2=4*physicalSignedWeakModeEnergy u (q:ℤ) := by
  rw [actual_phase_pair_vector_norm Q,actual_classical_mode_pair_signed_energy H P U q
    G.measuredHeight K.measuredHeight G.measuredSlope K.measuredSlope]
  obtain ⟨V,VE⟩:=physical_classical_mode_density_integral G.physical
  obtain ⟨W,WE⟩:=physical_classical_mode_density_integral K.physical
  rw [integral_add V W,VE,WE]
  field_simp [pi_ne_zero]

theorem actual_measured_phase_pair_projection {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) {u : DiskEnergyHilbert}
    (U : u∈periodicPhysicalClosure H P) {q : ℕ} (Q : 0<q) {F J v w : ℝ→ℝ}
    (G : PhysicalMeasuredClosedMode q F (physicalClosureHeight H (periodic_gradient_closure_le H P U)) u 0 v)
    (K : PhysicalMeasuredClosedMode q J (physicalClosureHeight H (periodic_gradient_closure_le H P U)) u (0-π/2) w):
    inner ℝ (physicalPhasePairVector G.physical K.physical) u=‖physicalPhasePairVector G.physical K.physical‖^2 := by
  unfold physicalPhasePairVector
  rw [inner_add_left,normalized_phase_actual_projection H P U Q G.physical _ G.measuredHeight G.measuredSlope,
    normalized_phase_actual_projection H P U Q K.physical _ K.measuredHeight K.measuredSlope,
    norm_add_sq_real,normalized_phase_actual_orthogonal Q G.physical K.physical 0 (0-π/2)
      (Or.inr (by simp [cos_pi_div_two]))]
  ring

#print axioms actual_measured_phase_pair_norm
#print axioms actual_measured_phase_pair_projection
end AdS4CFT3.DiskQES.Angular
