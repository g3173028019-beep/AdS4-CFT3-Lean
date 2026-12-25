import AdS4CFT3.DiskQESAngularWeightedFinitePairings
import AdS4CFT3.DiskQESAngularWeightedPhysicalEntropy
import AdS4CFT3.DiskQESAngularSmoothPhysicalEntropyComplete

/-!
# Cubic entropy of the genuinely noncompact corrected harmonic QES

No independent finite-energy or source-pairing hypotheses remain
for the endpoint-weighted correction. The linearized equation for
the leading compact-supported continuous force makes the correction
cross term cancel, leaving the exact physical radial quartic
coefficient at order epsilon^3.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_weighted_corrected_cubic_entropy {n : ℕ} (N : 1<n) {j k l : ℝ→ℝ}
    (J : InteriorSource j) (K : EndpointWeightedSource n k) (L : EndpointWeightedSource (3*(n:ℝ)) l)
    (MK : Measurable k) (ML : Measurable l):
    Tendsto (fun eps:ℝ=>(correctedShapeEntropy (leadingRadial n j) (leadingAngular n j)
      (correctingRadial n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
      (correctingAngular n (fun t=> -response n k t) (fun t=> -response (3*n) l t))
      (harmonicSourceValue n j (response n j) (fun _=>0))
      (harmonicSourceValue n j (fun t=> -response n k t) (fun t=> -response (3*n) l t)) eps+
      eps*(∫x,fullQuad (leadingRadial n j) (leadingAngular n j) x ∂diskMeasure))/eps^3)
      (𝓝[>] (0:ℝ))
      (𝓝 (-(∫t in Ioo (0:ℝ) 1,harmonicQuartic n t (response n j t) (deriv (response n j) t)))) := by
  have N1:1<(n:ℝ):=by exact_mod_cast N
  have U:=weighted_rim_height_zero N1 K
  have A:=weighted_axis_height_zero N1 K
  have V: Tendsto (fun t=> -response n k t) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using U.neg
  have W: Tendsto (fun t=> -response n k t) (𝓝[<] (1:ℝ)) (𝓝 0):=by simpa using A.neg
  exact harmonic_shape_entropy_cubic N J (fun t T=>(weighted_response_deriv (endpoint_source_is_split K) T).neg.differentiableAt)
    V W (harmonic_radial_ae_measurable n J) (harmonic_angular_measurable n J).aemeasurable
    (weighted_correction_measure_jets (n:=(n:ℝ)) MK ML).1 (weighted_correction_measure_jets (n:=(n:ℝ)) MK ML).2
    (response_measured_quad_quartic N1 J).1 (weighted_correction_quad_integrable N1 K L MK ML)
    (response_measured_quad_quartic N1 J).2
    (self_source_measure_integrable N1 J) (weighted_projected_source_cross_measured_integrable N1 J K L MK ML)
    (radial_response_pair_integrable N1 J J) (actual_source_response_integrable N1 J J)
    (weighted_neg_response_pair_integrable N1 J K MK) (weighted_neg_source_response_integrable N1 J K)

#print axioms actual_weighted_corrected_cubic_entropy
end AdS4CFT3.DiskQES.Angular
