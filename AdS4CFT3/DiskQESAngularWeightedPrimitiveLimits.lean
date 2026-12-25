import AdS4CFT3.DiskQESWeightedEndpointAnalysis
import AdS4CFT3.DiskQESAngularEndpointWeightedSource

/-!
# Actual weighted Green coefficients at the two endpoints

Finite full branch-product integrals give continuous primitives
on the closed chart. At the rim, the anchor-weighted source
tends to zero, so its normalized primitive fromRim/t tends to
zero. This is what removes the potentially divergent J_n factor
in the true radial current, without assuming support-separated
sources.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Renyi.Disk

theorem weighted_coeff_closed_cont {n : ℝ} {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    ContinuousOn (fromRim n j) (Icc 0 1) ∧ ContinuousOn (toAxis n j) (Icc 0 1) :=
  ⟨full_primitive_cont (endpoint_anchor_integrable S),full_tail_cont (endpoint_regular_integrable S)⟩

theorem weighted_rim_primitive_small {n : ℝ} {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    Tendsto (fun t=>fromRim n j t/t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  weighted_primitive_rim_small S.anchorRim

theorem weighted_tail_norm_vanishes {n : ℝ} {j : ℝ→ℝ} (S : EndpointWeightedSource n j):
    Tendsto (fun t=>∫x in t..(1:ℝ),‖anchorMode n x*j x‖) (𝓝[<] (1:ℝ)) (𝓝 0) := by
  have H:=endpoint_closed_axis_limit (full_tail_cont (endpoint_anchor_integrable S).norm)
  simpa using H

#print axioms weighted_rim_primitive_small
#print axioms weighted_tail_norm_vanishes
end AdS4CFT3.DiskQES.Angular
