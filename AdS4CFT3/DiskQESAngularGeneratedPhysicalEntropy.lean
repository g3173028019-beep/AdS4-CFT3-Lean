import AdS4CFT3.DiskQESAngularActualGeneratedResidual
import AdS4CFT3.DiskQESAngularWeightedCubicEntropy

/-!
# Corrected noncompact physical harmonic QES from a single actual source

For integer angular mode n≥2 and a continuous compact-interior
leading source, the physical geometric cubic Euler correction is
well-defined with its own actual generated noncompact n/3n sources.
It has a verified finite-energy weighted Green solution; the
renormalized true physical-z cutoff entropy equals the corrected
shape entropy at each positive semiclassical coupling, and its
cubic expansion equals the standard integrated radial quartic.

This is the fixed affine spatial entropy model, not a claim
of a global nonlinear QES solution for every CFT state.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def generatedCorrectedShapeEntropy (n : ℝ) (j : ℝ→ℝ) :=
  correctedShapeEntropy (leadingRadial n j) (leadingAngular n j)
    (correctingRadial n (fun t=> -response n (generatedOne n j) t)
      (fun t=> -response (3*n) (generatedThree n j) t))
    (correctingAngular n (fun t=> -response n (generatedOne n j) t)
      (fun t=> -response (3*n) (generatedThree n j) t))
    (harmonicSourceValue n j (response n j) (fun _=>0))
    (harmonicSourceValue n j (fun t=> -response n (generatedOne n j) t)
      (fun t=> -response (3*n) (generatedThree n j) t))

theorem actual_generated_physical_entropy {n : ℝ} (N : 2≤n) {j : ℝ→ℝ}
    (J : InteriorSource j) {eps : ℝ} (P : 0<eps):
    Tendsto (correctedPhysicalEntropy n j (generatedOne n j) (generatedThree n j) eps)
      (𝓝[>] (0:ℝ)) (𝓝 (-2*π/eps+generatedCorrectedShapeEntropy n j eps)) := by
  have N1:1<n:=by linarith only [N]
  obtain ⟨K,L⟩:=generated_endpoint_weighted N J
  obtain ⟨MK,ML⟩:=measurable_generated_sources n J
  exact actual_weighted_corrected_physical_entropy N1 J K L MK ML P

theorem actual_generated_cubic_entropy {n : ℕ} (N : 2≤n) {j : ℝ→ℝ}
    (J : InteriorSource j):
    Tendsto (fun eps:ℝ=>(generatedCorrectedShapeEntropy n j eps+
      eps*(∫x,fullQuad (leadingRadial n j) (leadingAngular n j) x ∂diskMeasure))/eps^3)
      (𝓝[>] (0:ℝ))
      (𝓝 (-(∫t in Ioo (0:ℝ) 1,harmonicQuartic n t (response n j t) (deriv (response n j) t)))) := by
  have N1:1<n:=by omega
  have N2:2≤(n:ℝ):=by exact_mod_cast N
  obtain ⟨K,L⟩:=generated_endpoint_weighted N2 J
  obtain ⟨MK,ML⟩:=measurable_generated_sources n J
  exact actual_weighted_corrected_cubic_entropy N1 J K L MK ML

theorem actual_generated_correction_measured_energy {n : ℝ} (N : 2≤n) {j : ℝ→ℝ} (J : InteriorSource j):
    Integrable (fullQuad (correctingRadial n (fun t=> -response n (generatedOne n j) t)
        (fun t=> -response (3*n) (generatedThree n j) t))
      (correctingAngular n (fun t=> -response n (generatedOne n j) t)
        (fun t=> -response (3*n) (generatedThree n j) t))) diskMeasure := by
  have N1:1<n:=by linarith only [N]
  obtain ⟨K,L⟩:=generated_endpoint_weighted N J
  obtain ⟨MK,ML⟩:=measurable_generated_sources n J
  exact weighted_correction_quad_integrable N1 K L MK ML

#print axioms actual_generated_physical_entropy
#print axioms actual_generated_cubic_entropy
#print axioms actual_generated_correction_measured_energy
end AdS4CFT3.DiskQES.Angular
