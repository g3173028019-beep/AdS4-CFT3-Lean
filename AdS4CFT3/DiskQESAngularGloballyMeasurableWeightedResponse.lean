import AdS4CFT3.DiskQESWeightedPrimitiveMeasurable
import AdS4CFT3.DiskQESAngularGeneratedSourceInterior
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Global measurability of the actual generated profiles and correction

Unlike compact source theory, we do not require continuity or
integrability of the response outside the physical disk. The exact
Bochner-oriented primitive functions are globally measurable under
source measurability, and the actual generated source inherits
measurability from the nonlinear radial and angular expressions,
including the total derivative.
-/
noncomputable section
open Real Set Filter MeasureTheory
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk Harmonic

theorem measurable_weighted_primitives (n : ℝ) {j : ℝ→ℝ} (J : Measurable j):
    Measurable (fromRim n j) ∧ Measurable (toAxis n j) := by
  have A:Measurable (anchorMode n):=by unfold anchorMode U B ratio;fun_prop
  have B0:Measurable (U n):=by unfold U B ratio;fun_prop
  exact ⟨measurable_oriented_primitive (A.mul J) 0,measurable_oriented_tail (B0.mul J) 1⟩

theorem measurable_weighted_response (n : ℝ) {j : ℝ→ℝ} (J : Measurable j):
    Measurable (response n j) := by
  obtain ⟨A,B0⟩:=measurable_weighted_primitives n J
  unfold response anchorMode U B ratio
  fun_prop

theorem measurable_weighted_slope (n : ℝ) {j : ℝ→ℝ} (J : Measurable j):
    Measurable (responseSlope n j) := by
  obtain ⟨A,B0⟩:=measurable_weighted_primitives n J
  unfold responseSlope modeSlope vel B ratio
  fun_prop

theorem measurable_generated_sources (n : ℝ) {j : ℝ→ℝ} (J : InteriorSource j):
    Measurable (generatedOne n j) ∧ Measurable (generatedThree n j) := by
  have U0:=measurable_weighted_response n J.continuous.measurable
  have V:=measurable_weighted_slope n J.continuous.measurable
  constructor
  · unfold generatedOne sourceOne angOne modeRadialEnergy modeAngularEnergy angularWeight AnnularRT.ang
    fun_prop
  · unfold generatedThree sourceThree angThree modeRadialEnergy modeAngularEnergy angularWeight AnnularRT.ang
    fun_prop

#print axioms measurable_generated_sources
end AdS4CFT3.DiskQES.Angular
