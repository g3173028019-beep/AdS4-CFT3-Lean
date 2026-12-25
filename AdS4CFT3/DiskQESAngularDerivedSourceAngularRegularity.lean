import AdS4CFT3.DiskQESAngularCubicSourceDerivativeUniformBound
import AdS4CFT3.DiskQESAngularWeightedSourceDerivativeContinuity

/-!
# Physical angular source regularity follows from stronger input amplitudes
For genuine common-support leading source Fourier data,
an additional summability ∑ n_i M_i<∞ suffices to
derive, not merely assume, the angular Sobolev regularity
of the actual two weighted nonlinear cubic currents.
Their literal angular derivatives are jointly continuous
on the physical interior and uniformly bounded up to its
singular ends; hence both are L² on the actual finite
product measure. The full angular slices are actual C¹
and physically periodic.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

local instance : IsFiniteMeasure diskMeasure:=by unfold diskMeasure;infer_instance

theorem actual_infinite_cubic_source_angular_regular {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (H : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    (S : Summable (fun i=>(n i:ℝ)*M i)):
    PhysicalCubicSourceAngularRegularity (infiniteClosedGraph n α j) := by
  let h:=infiniteClosedGraph n α j
  let B:=sqrt (2*infinitePhysicalEnergySup a b c M)
  let D:=sqrt (infinitePhysicalEnergySup a b c (fun i=>(n i:ℝ)*M i))
  have H0:=infinite_closed_graph_physical H.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  obtain ⟨RC,AC⟩:=actual_cubic_weighted_derivative_continuous_on_chart H.smooth α
  have R:MemLp (actualAngularDerivative (cubicWeightedRadialSource h)) 2 diskMeasure:=by
    apply MemLp.of_bound (open_physical_chart_aemeasurable RC).aestronglyMeasurable (3*B^2*D)
    filter_upwards [ae_actual_depth] with x X
    rw [Real.norm_eq_abs]
    exact (actual_infinite_cubic_source_angular_derivative_uniform H α S X).1
  have A:MemLp (actualAngularDerivative (cubicWeightedAngularSource h)) 2 diskMeasure:=by
    apply MemLp.of_bound (open_physical_chart_aemeasurable AC).aestronglyMeasurable (3*B^2*D)
    filter_upwards [ae_actual_depth] with x X
    rw [Real.norm_eq_abs]
    exact (actual_infinite_cubic_source_angular_derivative_uniform H α S X).2
  refine ⟨⟨fun t T=>(actual_cubic_weighted_source_angular_C1 H.smooth α T).1,
    fun t T φ=>(actual_cubic_weighted_source_periodic H0 P T φ).1,R⟩,
    ⟨fun t T=>(actual_cubic_weighted_source_angular_C1 H.smooth α T).2,
    fun t T φ=>(actual_cubic_weighted_source_periodic H0 P T φ).2,A⟩⟩

#print axioms actual_infinite_cubic_source_angular_regular
end AdS4CFT3.DiskQES.Angular
