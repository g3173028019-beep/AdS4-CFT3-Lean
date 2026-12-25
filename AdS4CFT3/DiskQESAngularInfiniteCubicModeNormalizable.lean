import AdS4CFT3.DiskQESAngularInfiniteCubicStrongModeC2
import AdS4CFT3.DiskQESAngularInfiniteCubicModeRimCurrents
import AdS4CFT3.DiskQESAngularFiniteModePhysicalNormalizable

/-!
# True non-axisymmetric cubic QES normalizable UV coefficient

For every positive actual Fourier frequency, the full
completed periodic cubic correction has a C² interior
radial mode with genuine finite energy and zero rim trace.
Its source moment bounds are inherited from the actual
infinite leading graph. Subtracting the genuine radial
nonlinear source current gives a physical shifted flux with
integrable derivative at the rim. Therefore the actual
radial mode has the standard t³ UV coefficient, equal to
one third of the actual physical current limit. This is
modewise, and not yet a pointwise summed UV series theorem.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_infinite_cubic_positive_mode_normalizable {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    (q : ℕ) (Q : 0<q) (β : ℝ):
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
    let U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
    let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U)
    ∃(v:ℝ→ℝ) (ℓ:ℝ),ContDiffOn ℝ 2 v (Ioo (0:ℝ) 1) ∧
      MixedModeResponse q (infiniteCubicModeSource n α j q β) v ∧
      v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment z q β ∧
      deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) q β ∧
      Tendsto (fun t=>radialWeight t*deriv v t) (𝓝[>] (0:ℝ)) (𝓝 ℓ) ∧
      Tendsto (fun t=>deriv v t/t^2) (𝓝[>] (0:ℝ)) (𝓝 ℓ) ∧
      Tendsto (fun t=>v t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (ℓ/3)) := by
  dsimp only
  obtain ⟨v,V,E,Mv,Md,R,A,L⟩:=actual_infinite_cubic_mode_C2 H α O q β
  let h:=infiniteClosedGraph n α j
  let A0:=cubicSourceRadialCosMoment h q β
  let B0:=cubicSourceAngularSinMoment h q β
  have DA:∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>radialWeight x*deriv v x-A0 x)
      ((q:ℝ)^2*angularWeight t*v t+(q:ℝ)*B0 t) t:=by
    intro t T
    have E0:=E.equation t T
    have E1:=actual_infinite_cubic_radial_cos_moment_derivative H.smooth α q β T
    apply (E0.fun_sub E1).congr_deriv
    unfold infiniteCubicModeSource B0 h
    ring
  obtain ⟨ℓ,F,D,N⟩:=actual_finite_sourced_mode_normalizable q E.jets (L Q) R
    (actual_infinite_cubic_source_moment_rim_limits H α q β).1
    (actual_infinite_cubic_angular_source_rim_integrable H α q β) DA
  exact ⟨v,ℓ,V,E,Mv,Md,F,D,N⟩

#print axioms actual_infinite_cubic_positive_mode_normalizable
end AdS4CFT3.DiskQES.Angular
