import AdS4CFT3.DiskQESAngularEndpointWeightedSource
import AdS4CFT3.DiskQESAngularWeightedCubicResidual

/-!
# Actual cubic harmonic QES without forced compactness of the source

The leading compact-interior continuous force generates genuine
noncompact cubic n/3n forcing. Both split-weighted Green kernels
are integrable as proved by their true endpoint profiles. The
correction with these actual sources cancels the cubic nonlinear
Euler residual on the physical chart, without compact cutoffs
applied to either generated harmonic.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic Renyi.Disk

theorem generated_sources_actual_deriv (n : ℝ) {j : ℝ→ℝ} (J : InteriorSource j)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    generatedOne n j t=sourceOne n (response n j) (deriv (response n j)) t ∧
    generatedThree n j t=sourceThree n (response n j) (deriv (response n j)) t := by
  have A:(fun x=>radOne n (response n j) (responseSlope n j) x)=ᶠ[𝓝 t]
      radOne n (response n j) (deriv (response n j)):=by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    unfold radOne modeRadialEnergy
    rw [(response_deriv n J X).deriv]
  have B:(fun x=>radThree n (response n j) (responseSlope n j) x)=ᶠ[𝓝 t]
      radThree n (response n j) (deriv (response n j)):=by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    unfold radThree modeRadialEnergy
    rw [(response_deriv n J X).deriv]
  constructor
  · unfold generatedOne sourceOne
    rw [A.deriv_eq]
    unfold angOne modeRadialEnergy;rw [(response_deriv n J T).deriv]
  · unfold generatedThree sourceThree
    rw [B.deriv_eq]
    unfold angThree modeRadialEnergy;rw [(response_deriv n J T).deriv]

theorem actual_generated_harmonic_QES_residual {n : ℝ} (N : 2≤n) {j : ℝ→ℝ}
    (J : InteriorSource j) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    Tendsto (fun eps:ℝ=>(nonlinearGraphEuler
        (correctedGraph (pureMode n (response n j)) (cubicCorrection n (generatedOne n j)
          (generatedThree n j)) eps) t φ-
        eps*jacobiPDE (pureMode n (response n j)) t φ)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  have N1:1<n:=by linarith only [N]
  have U:=response_radial_C2 N1 J
  obtain ⟨K,L⟩:=actual_generated_split_sources N J
  apply physical_corrected_QES_residual (pure_mode_jets U) (weighted_correction_jets N1 K L) T φ _ rfl
  rw [actual_weighted_cubic_correction_equation N1 K L T φ,actual_cubic_harmonic_divergence U T φ]
  rw [cubic_euler_harmonics n (response n j) (deriv (response n j)) (radOne_diff U T) (radThree_diff U T) φ,
      (generated_sources_actual_deriv n J T).1,(generated_sources_actual_deriv n J T).2]
  ring

#print axioms actual_generated_harmonic_QES_residual
end AdS4CFT3.DiskQES.Angular
