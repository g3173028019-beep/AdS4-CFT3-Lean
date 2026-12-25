import AdS4CFT3.DiskQESAngularPositiveModeGreenReadout
import AdS4CFT3.DiskQESAngularCubicHomogeneousAnchorWork
import AdS4CFT3.DiskQESAngularInfiniteCubicModeFullEnergy

/-!
# Exact actual normalizable Green source readout for the infinite cubic QES
For every positive integer output frequency and real phase,
the full reconstructed weak periodic cubic graph has a true
classical strong radial mode. Its actual standard UV
normalizable coefficient is determined, with no residual
boundary datum, by the genuine measured nonlinear physical
source current moments and the exact regular homogeneous
AdS₄ boundary probe U_q:
    ℓ(q,β)=∫₀¹[A_q(t) U_q′(t)−q B_q(t) U_q(t)]dt,
    v(t)/t³→ℓ(q,β)/3.
Both source work integrals are truly integrable, both endpoints
are the actual physical ones and the axis Wronskian flux is
derived zero by finite energy plus reflected p degeneracy.
This holds also for the exceptional dipole q=1. It is the
modewise physical holographic shape-response coefficient
instead of an assumed Green branch or UV expansion.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology ContDiff
namespace AdS4CFT3.DiskQES.Angular
open Harmonic Renyi.Disk

def physicalCubicModeBoundaryFlux (h : ℝ→ℝ→ℝ) (q : ℕ) (β : ℝ) :=
  ∫t in Ioo (0:ℝ) 1,cubicSourceRadialCosMoment h q β t*deriv (U (q:ℝ)) t-
    (q:ℝ)*cubicSourceAngularSinMoment h q β t*U (q:ℝ) t

theorem actual_infinite_cubic_positive_mode_green_coefficient {n : ℕ→ℕ} {j : ℕ→ℝ→ℝ}
    {a b c C : ℝ} {M : ℕ→ℝ} (H : CommonSupportFourierData n j a b c C M)
    (α : ℕ→ℝ) (O : OrthogonalPhaseFamily n α) (q : ℕ) (Q : 0<q) (β : ℝ):
    let h:=infiniteClosedGraph n α j
    let G:=physicalCubicModeBoundaryFlux h q β
    let H0:=infinite_closed_graph_physical H.smooth α O
    let P:=infinite_closed_graph_circle_periodic n α j
    let B0:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
      (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
    let u:=periodicCubicWeakCorrection H0 P B0 (fun x X=>actual_infinite_quad_uniform_bound H α X)
    let V0:u∈periodicPhysicalClosure H0 P:=(periodicPhysicalClosure H0 P).starProjection_apply_mem _
    let z:=physicalClosureHeight H0 (periodic_gradient_closure_le H0 P V0)
    ∃v:ℝ→ℝ,ContDiffOn ℝ 2 v (Ioo (0:ℝ) 1) ∧
      MixedModeResponse q (infiniteCubicModeSource n α j q β) v ∧
      v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment z q β ∧
      deriv v=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] weakPointwiseCosMoment (weakUnweightedR u) q β ∧
      IntegrableOn (fun t=>radialWeight t*(deriv v t)^2) (Ioo (0:ℝ) 1) volume ∧
      IntegrableOn (fun t=>(q:ℝ)^2*angularWeight t*(v t)^2) (Ioo (0:ℝ) 1) volume ∧
      Tendsto v (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto v (𝓝[<] (1:ℝ)) (𝓝 0) ∧
      Tendsto (fun t=>radialWeight t*deriv v t) (𝓝[>] (0:ℝ)) (𝓝 G) ∧
      Tendsto (fun t=>deriv v t/t^2) (𝓝[>] (0:ℝ)) (𝓝 G) ∧
      Tendsto (fun t=>v t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (G/3)) := by
  dsimp only
  let h:=infiniteClosedGraph n α j
  let G:=physicalCubicModeBoundaryFlux h q β
  let A:=cubicSourceRadialCosMoment h q β
  let B:=cubicSourceAngularSinMoment h q β
  obtain ⟨v,ℓ,VC,V,Vm,Vd,R,W,L0,F,D,N,L1⟩:=
    actual_infinite_cubic_positive_mode_complete_endpoints H α O q Q β
  have B0:0 ≤ infinitePhysicalEnergySup a b c M:=mul_nonneg (sq_nonneg _)
    (uniform_physical_energy_envelope_nonneg H.smooth.uniform.gap H.rim_positive H.middle H.axis_interior)
  have E:∀t∈Ioo (0:ℝ) 1,HasDerivAt (fun x=>radialWeight x*deriv v x-A x)
      ((q:ℝ)^2*angularWeight t*v t+(q:ℝ)*B t) t:=fun t T=>
    actual_infinite_cubic_mode_shifted_equation H.smooth α q β V T
  obtain ⟨AI,BI⟩:=actual_cubic_source_anchor_work_integrable (infinite_closed_graph_physical H.smooth α O)
    B0 (fun x X=>actual_infinite_quad_uniform_bound H α X) q Q β
      (actual_infinite_cubic_angular_source_rim_integrable H α q β)
  have Aax:Tendsto A (𝓝[<] (1:ℝ)) (𝓝 0):=actual_cubic_radial_source_axis_zero B0
    (fun x X=>actual_infinite_quad_uniform_bound H α X) q β
  have Au:Tendsto A (𝓝[>] (0:ℝ)) (𝓝 0):=(actual_infinite_cubic_source_moment_rim_limits H α q β).1
  have X:ℓ=G:=actual_positive_mode_normalizable_green_readout Q V.jets E R L1 Aax Au F N AI BI
  rw [X] at F D N
  exact ⟨v,VC,V,Vm,Vd,R,W,L0,L1,F,D,N⟩

#print axioms actual_infinite_cubic_positive_mode_green_coefficient
end AdS4CFT3.DiskQES.Angular
