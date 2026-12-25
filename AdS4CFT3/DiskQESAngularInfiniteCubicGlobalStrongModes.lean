import AdS4CFT3.DiskQESAngularInfiniteCubicLocalStrongModes
import AdS4CFT3.DiskQESLocalModalClassicalGluing
import AdS4CFT3.DiskQESAngularWeakFourierWeightedBounds
import AdS4CFT3.DiskQESAngularFinitePositiveModeRim

/-!
# Actual global interior classical, finite-energy cubic Fourier modes

Every fixed positive frequency/phase of the completed
cubic weak QES graph has an actual classical radial
representative on the whole physical open interval. Its
literal slope is a.e. the measured weak radial moment;
its literal angular mode amplitude comes from the a.e.
full-circle derivative identity. The actual weighted L²
moment estimates transfer to this representative, proving
finite physical Jacobi energy. These imply the true
vanishing pointwise conformal-rim trace for positive modes.
No assertion of simultaneous differentiability of the
entire corrected Fourier series is needed.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

def infiniteCubicModeSource (n : ℕ→ℕ) (α : ℕ→ℝ) (j : ℕ→ℝ→ℝ)
    (q : ℕ) (β : ℝ) (t : ℝ) : ℝ :=
  (q:ℝ)*cubicSourceAngularSinMoment (infiniteClosedGraph n α j) q β t+
    (∫φ in Ioc (0:ℝ) (2*π),infiniteCubicSourceR n α j t φ*cos ((q:ℝ)*φ+β))

theorem actual_classical_representative_mode_energy {h₀ : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h₀) (P : CirclePeriodicGraph h₀) {u : DiskEnergyHilbert}
    (U : u∈periodicPhysicalClosure H P) (q : ℕ) (β : ℝ) {v : ℝ→ℝ}
    (E : v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment
      (physicalClosureHeight H (periodic_gradient_closure_le H P U)) q β)
    (D : deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) q β):
    IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume ∧
    IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume := by
  obtain ⟨R,A⟩:=full_periodic_gradient_weighted_mode_integrable u q β
  constructor
  · apply R.congr
    filter_upwards [D] with t T
    rw [T]
  · apply A.congr
    filter_upwards [E,actual_periodic_angular_moment_ae H P U q β] with t T X
    rw [T,X]
    ring

theorem actual_infinite_cubic_global_strong_mode {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ} {a b c C : ℝ} {M : ℕ→ℝ}
    (H : CommonSupportFourierData n j a b c C M) (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α)
    (q : ℕ) (β : ℝ):
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
    let U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
    let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U)
    ∃v:ℝ→ℝ,MixedModeResponse q (infiniteCubicModeSource n α j q β) v ∧
      v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment z q β ∧
      deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) q β ∧
      IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume ∧
      IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume ∧
      (0<q→Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0)) := by
  dsimp only
  have H0:=infinite_closed_graph_physical H.smooth α O
  have P:=infinite_closed_graph_circle_periodic n α j
  have B:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  let u:=periodicCubicWeakCorrection H0 P B (fun x X=>actual_infinite_quad_uniform_bound H α X)
  have U:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
  let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P U)
  let f:=weakPointwiseCosMoment z q β
  let g:=weakPointwiseCosMoment (weakUnweightedR u) q β
  let F:=infiniteCubicModeSource n α j q β
  have W:∀k:ℕ,∃v:ℝ→ℝ,LocalPhysicalClassicalMode q F f g (physicalModalWindowLower k) (physicalModalWindowUpper k) v:=by
    intro k
    obtain ⟨R,RS,S⟩:=physical_modal_window_contract k
    obtain ⟨v,A,E,D,J⟩:=actual_infinite_cubic_mode_local_strong H α O q β R RS S
    refine ⟨v,A,E,D,?_⟩
    intro t T
    obtain ⟨A0,A1,A2⟩:=J t T
    refine ⟨A0,A1,A2.congr_deriv ?_⟩
    unfold F infiniteCubicModeSource
    ring
  obtain ⟨v,V,E,D⟩:=actual_physical_modal_global_interior_glue q F f g W
  obtain ⟨R,A⟩:=actual_classical_representative_mode_energy H0 P U q β E D
  exact ⟨v,V,E,D,R,A,fun Q=>finite_positive_mode_actual_rim_zero Q V.jets R A⟩

#print axioms actual_infinite_cubic_global_strong_mode
end AdS4CFT3.DiskQES.Angular
