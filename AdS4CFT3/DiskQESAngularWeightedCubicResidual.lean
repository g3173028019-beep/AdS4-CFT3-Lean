import AdS4CFT3.DiskQESAngularWeightedSourceConvolution
import AdS4CFT3.DiskQESNonradialPhysicalHarmonicCorrection

/-!
# Actual cubic physical Euler residual for potentially noncompact sources

The leading harmonic need not generate compactly supported cubic
forcing. Using the split-weighted Green convolution, we derive
the same true n/3n C² correction and nonlinear mean-curvature
residual cancellation whenever the physical split integrals
converge. Boundary work and finite integrated entropy for those
noncompact sourced corrections are still separate conditions.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk Harmonic

theorem weighted_correction_radial_d {n : ℝ} {j k : ℝ→ℝ}
    (J : SplitWeightedSource n j) (K : SplitWeightedSource (3*n) k) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    HasDerivAt (fun x=>cubicCorrection n j k x φ)
      (-(responseSlope n j t*cos (n*φ))-responseSlope (3*n) k t*cos (3*n*φ)) t :=
  (((weighted_response_deriv J T).mul_const (cos (n*φ))).neg).sub
    ((weighted_response_deriv K T).mul_const (cos (3*n*φ)))

theorem weighted_correction_flux_formula {n : ℝ} {j k : ℝ→ℝ}
    (J : SplitWeightedSource n j) (K : SplitWeightedSource (3*n) k) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    radialWeight t*deriv (fun x=>cubicCorrection n j k x φ) t=
      -(p t*deriv (response n j) t)*cos (n*φ)-
        (p t*deriv (response (3*n) k) t)*cos (3*n*φ) := by
  rw [(weighted_correction_radial_d J K T φ).deriv,(weights_agree t).1,
    (weighted_response_deriv J T).deriv,(weighted_response_deriv K T).deriv];ring

theorem weighted_correction_current_d {n : ℝ} (N : 1<n) {j k : ℝ→ℝ}
    (J : SplitWeightedSource n j) (K : SplitWeightedSource (3*n) k) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    HasDerivAt (fun x=>radialWeight x*deriv (fun r=>cubicCorrection n j k r φ) x)
      (-(n^2*w t*response n j t+j t)*cos (n*φ)-
        ((3*n)^2*w t*response (3*n) k t+k t)*cos (3*n*φ)) t := by
  have N3:1<3*n:=by linarith
  have A:=((actual_weighted_response_equation N J T).neg).mul_const (cos (n*φ))
  have B:=(actual_weighted_response_equation N3 K T).mul_const (cos (3*n*φ))
  apply (A.fun_sub B).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  exact weighted_correction_flux_formula J K X φ

theorem actual_weighted_cubic_correction_equation {n : ℝ} (N : 1<n)
    {j k : ℝ→ℝ} (J : SplitWeightedSource n j) (K : SplitWeightedSource (3*n) k)
    {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ) :
    jacobiPDE (cubicCorrection n j k) t φ= -j t*cos (n*φ)-k t*cos (3*n*φ) := by
  unfold jacobiPDE
  rw [(weighted_correction_current_d N J K T φ).deriv,correction_angular_second,(weights_agree t).2];ring

theorem actual_weighted_harmonic_QES_residual {n : ℝ} (N : 1<n) {u : ℝ→ℝ} (U : radialC2 u)
    (J : SplitWeightedSource n (sourceOne n u (deriv u)))
    (K : SplitWeightedSource (3*n) (sourceThree n u (deriv u))) {t : ℝ}
    (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    Tendsto (fun eps:ℝ=>(nonlinearGraphEuler
        (correctedGraph (pureMode n u) (cubicCorrection n (sourceOne n u (deriv u))
          (sourceThree n u (deriv u))) eps) t φ-
        eps*jacobiPDE (pureMode n u) t φ)/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  apply physical_corrected_QES_residual (pure_mode_jets U) (weighted_correction_jets N J K) T φ _ rfl
  rw [actual_weighted_cubic_correction_equation N J K T φ,actual_cubic_harmonic_divergence U T φ]
  rw [cubic_euler_harmonics n u (deriv u) (radOne_diff U T) (radThree_diff U T) φ]
  ring

#print axioms actual_weighted_harmonic_QES_residual
end AdS4CFT3.DiskQES.Angular
