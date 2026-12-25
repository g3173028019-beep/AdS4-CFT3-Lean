import AdS4CFT3.DiskQESAngularInfiniteCubicModeNormalizable
import AdS4CFT3.DiskQESAngularFinitePositiveModeAxisTrace

/-!
# One actual classical cubic positive mode with both physical endpoints
The already verified actual normalizable representative
and the actual global finite-energy C² representative
have the same measured height and derivative moments.
Therefore their finite-energy properties transfer by
actual a.e. identities. The genuine q>0 axis trace
theorem gives actual vanishing at t=1. This packages
the full physical mode: continuous second derivative,
strong weighted Jacobi equation, true measured weak
identification, global finite energy, derived UV
normalizable coefficient and actual derived axis
zero trace, all on the same representative.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace AdS4CFT3.DiskQES.Angular
open Harmonic

theorem actual_infinite_cubic_positive_mode_complete_endpoints {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (H : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (q : ℕ) (Q : 0<q) (β : ℝ):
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
      IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume ∧
      IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume ∧
      Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun t=>radialWeight t*deriv v t) (𝓝[>] (0:ℝ)) (𝓝 ℓ) ∧
      Tendsto (fun t=>deriv v t/t^2) (𝓝[>] (0:ℝ)) (𝓝 ℓ) ∧
      Tendsto (fun t=>v t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (ℓ/3)) ∧
      Tendsto v (𝓝[<] (1:ℝ)) (𝓝 0) := by
  dsimp only
  obtain ⟨v,ℓ,VC,V,Vm,Vd,F,D,N⟩:=actual_infinite_cubic_positive_mode_normalizable H α O q Q β
  obtain ⟨w,WC,W,Wm,Wd,R,A,L⟩:=actual_infinite_cubic_mode_C2 H α O q β
  have E:=Wm.trans Vm.symm
  have E0:=Wd.trans Vd.symm
  have R0:IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume:=by
    apply R.congr
    filter_upwards [E0] with t T
    rw [T]
  have A0:IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume:=by
    apply A.congr
    filter_upwards [E] with t T
    rw [T]
  exact ⟨v,ℓ,VC,V,Vm,Vd,R0,A0,finite_positive_mode_actual_rim_zero Q V.jets R0 A0,F,D,N,
    finite_positive_mode_actual_axis_zero Q V.jets R0 A0⟩

#print axioms actual_infinite_cubic_positive_mode_complete_endpoints
end AdS4CFT3.DiskQES.Angular
